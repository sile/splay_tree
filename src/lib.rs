//! Splay tree based data structures
#![cfg_attr(not(feature = "std"), no_std)]
#![warn(missing_docs)]

#[cfg(not(feature = "std"))]
extern crate alloc;

// The modules below refer to `crate::std::xxx` so that they work with and
// without the `std` feature: with `std` this is the real prelude, without it
// the paths are mapped onto `alloc` and `core`.
mod std {
    #[cfg(feature = "std")]
    pub use std::*;

    #[cfg(not(feature = "std"))]
    pub use alloc::vec;
    #[cfg(not(feature = "std"))]
    pub use core::{borrow, cmp, hash, iter, mem, ops, slice};
}

pub mod heap;
mod iter;
pub mod map;
pub mod set;
mod tree_core;
mod vec_like;

#[doc(inline)]
pub use map::SplayMap;

#[doc(inline)]
pub use set::SplaySet;

#[doc(inline)]
pub use heap::SplayHeap;
