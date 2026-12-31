//! Standalone Symbol Game.
//!
//! - [`domain`]: exact problem, moves, host state, verification, rewriting. Pure.
//! - [`application`]: use cases over the domain (replay, preview, prompt). Pure.
//! - [`infrastructure`]: strict JSON and the request/response protocol.
//!
//! AuthorityEffect: None. An accepted transition means the named local check
//! passed on the named input, and nothing more.
#![forbid(unsafe_code)]

pub mod application;
pub mod domain;
pub mod infrastructure;
