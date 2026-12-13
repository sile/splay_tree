# RFC: Make a misused node index impossible to reach through safe code

## Summary

Change `Nodes::get_node` and `InOrderIter::new` from safe functions to `unsafe`
ones, with the index invariant written into their `# Safety` contracts, so that a
caller inside the crate has to acknowledge the invariant before it can index a
node. The indexing itself stays unchecked, so iteration keeps its current cost.

This does not restore a documented contract; it changes one. The functions are
safe today and become `unsafe`, which is permitted for crate-internal APIs but
is a real change in what the crate promises its own code.

## Motivation

Removing the `serde` feature closed the one way a caller outside the crate could
reach these functions with a bad index. The hole left is inside: `Nodes::get_node`
is a safe method whose `<&[Node] as Nodes>` implementation calls `get_unchecked`
with whatever index it is handed, so any code added to the crate later can cause
undefined behavior without writing `unsafe`.

An off-by-one is enough to do it. A helper in the style of `Tree::iter` that
starts the walk at `nodes.len()` instead of `nodes.len() - 1` is valid Rust, uses
no `unsafe`, and reaches `get_unchecked(len)` on a slice of length `len`. The
trait method and the constructor both accept the index without a word, so nothing
in the type signature or the compiler points at the mistake.

This is a small crate with a small surface, and the fix is cheap now. It gets
expensive later, once more code lives on top of a trait whose safety requirement
is written nowhere.

## Design

In `src/iter.rs`, the trait method and both implementations become `unsafe`:

```rust
pub trait Nodes {
    type Entry;

    /// # Safety
    ///
    /// `index` must be a valid index into the underlying node storage. For the
    /// slice implementations that means `index < len()`; for `OwnedNodes` that
    /// the slot holds `Some`.
    unsafe fn get_node(&mut self, index: NodeIndex)
        -> (Self::Entry, MaybeNodeIndex, MaybeNodeIndex);
}
```

The constructor states the same requirement, since it seeds the walk with a root:

```rust
impl<N: Nodes> InOrderIter<N> {
    /// # Safety
    ///
    /// `root` must be `None` or a valid index into `nodes`.
    pub unsafe fn new(root: MaybeNodeIndex, nodes: N) -> Self { .. }
}
```

`InOrderIter::next` then calls `unsafe { self.nodes.get_node(n) }`. The indices it
hands over come from `root` and from each node's `lft`/`rgt`, so its own safety
depends on the tree, not on anything local -- which is the reason to say so at the
boundary rather than pretend `next` can check it.

The two call sites in `src/tree_core.rs` (`Tree::iter`, `Tree::iter_mut`) wrap
`InOrderIter::new` in `unsafe` with a comment naming the invariant they rely on:
that `root` and every child index are `NULL_NODE` or below `nodes.len()`, which the
crate's own tree operations maintain.

`OwnedNodes::get_node` keeps its `expect("bug")` checks. Being `unsafe` does not
oblige it to stop checking, and a cheap assertion inside a function that cannot be
hot in the same way is worth keeping.

`Tree::node_ref` and `Tree::node_mut` already have this shape -- `pub unsafe fn`
with `get_unchecked` inside -- so this change makes `iter.rs` consistent with
`tree_core.rs` rather than inventing a new convention.

## Alternatives

Make the access checked instead. Replace `get_unchecked` with `&self[i]` and
`get_unchecked_mut` with `&mut self[i]`. This is the only option that stops the
off-by-one in the type system rather than in review, and it is a small diff. It
costs a bounds check per visited node on the iteration path, which is the hot
path of a structure whose selling point is its amortized cost, and it would make
`iter.rs` the one place in the crate that pays for a check `tree_core.rs` does not.
A `debug_assert!` on top of the unchecked access keeps the release cost at zero
and catches the mistake in tests, but leaves release builds relying on review
exactly as today.

Validate in the constructor and keep the interior unchecked, by introducing a
private `ValidNodeIndex` type that only `Tree` can mint. The invariant becomes a
type instead of a comment, and `Tree::iter` stays safe. It is the better design on
paper, but it reaches further than the problem: every index threaded through
`tree_core` would eventually want the same treatment, and the RFC would grow into
a refactor of the whole module. Worth doing if the crate is going to keep growing;
too much for closing one hole.

Leave it as it is, with the requirement documented in a comment on the trait
method. No code changes, no `unsafe` at the call sites. But a safety requirement
written in prose next to a safe function is exactly what the compiler cannot
enforce and what the next reader skips, which is how the current state came about.

## Open questions

Does making them `unsafe` actually prevent the mistake, or only announce it? It
announces it. A caller that writes `unsafe` without reading the contract compiles
just as well as before. The gain is that the off-by-one cannot be written silently
and that review sees an `unsafe` block and asks why it is sound. If that is judged
too weak, the checked-access alternative is the one that closes it properly, at the
stated cost.

Should `InOrderIter::new` be `unsafe`, or should it stay safe and be documented as
requiring a valid root? Making it `unsafe` is what forces the two in-crate call
sites to state what they rely on. The cost is an `unsafe` block at every future
call site, which is the intent, but it is worth deciding before the change is made
rather than after.

## Outcome
