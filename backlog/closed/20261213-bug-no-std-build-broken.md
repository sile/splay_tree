# Bug: `--no-default-features` does not build

## Summary

The crate advertises `no-std` support -- it is in `categories` in `Cargo.toml`, and
`src/lib.rs` carries `#![cfg_attr(not(feature = "std"), no_std)]` -- but building
with `--no-default-features` fails with 24 errors. The smallest input is the
single command `cargo check --no-default-features`.

## Reproduction

```
$ cargo check --no-default-features
```

on the current `main`, with the default toolchain.

## Observed behavior

Twenty-four errors. They fall into three groups:

```
error[E0554]: `#![feature]` may not be used on the stable release channel
 --> src/lib.rs:3:35
  |
3 | #![cfg_attr(not(feature = "std"), feature(alloc))]
```

```
error[E0659]: `alloc` is ambiguous
  --> src/lib.rs:12:13
   |
12 |     pub use alloc::*;
   |             ^^^^^ ambiguous name
note: `alloc` could also refer to the crate imported here
  --> src/lib.rs:8:1
 8 | pub extern crate alloc;
```

and, because the `mod std` shim in `lib.rs` never type-checks, every
`use std::...` in the other modules fails to resolve as well:

```
error[E0433]: cannot find module or crate `std` in this scope
 --> src/tree_core.rs:3:5
  |
3 | use std::borrow::Borrow;
```

The invariant it breaks is the one the manifest and the crate attribute both
state: that the crate builds without the `std` feature.

## Expected behavior

`cargo check --no-default-features` succeeds, as `categories = ["data-structures", "no-std"]`
in `Cargo.toml` and `#![cfg_attr(not(feature = "std"), no_std)]` in `src/lib.rs`
both promise. `#![feature(alloc)]` has been unnecessary since `alloc` was
stabilized in Rust 1.36, and `rust-version` is 1.88, so the attribute is stale
regardless.

## Notes

The errors after the first two are consequences rather than independent faults:
fixing the attribute and the ambiguity is what lets the `mod std` shim resolve,
which is what the `use std::...` lines depend on. The `core::u32` re-export in
that shim is separately deprecated, and `#[macro_use]` on the `extern crate
alloc` is unused.

Nothing in CI runs this command -- `.github/workflows/ci.yml` runs `cargo check --all`,
`cargo test --all`, `cargo fmt` and `cargo clippy --all`, all of which use the
default `std` feature -- so the breakage is not visible from a red build. Adding
the check to CI is what keeps the fix from regressing, and it belongs with this
fix rather than after it.

## Outcome

Fixed in #15.

`src/lib.rs` now has a single `crate::std` module that maps onto the real `std`
with the feature on, and onto `alloc`/`core` with it off; the other modules
refer to `crate::std::xxx` rather than `std::xxx`, so the shim actually applies.
The stale `feature(alloc)` attribute, the `alloc::*` glob and the unused
`fmt`/`u32` re-exports are gone.

CI runs `cargo check`, `cargo test` and `cargo clippy` with
`--no-default-features`, on the same stable/beta/nightly matrix as the default
feature, so the configuration cannot silently rot again.
