//! Repository checks, group 10.
//!
//! * [`mutations`]: runner for the Lean statement-mutation suites in `tests/`.
//! * [`zero_equivalence_models`], [`mirror_models`]: small finite models with
//!   a binary each.
//! * [`oq05_regime4`]: the Regime4 context / class-count functions exercised
//!   by `tests/test_oq05_regime4_class_count.rs`.
//! * [`pyjson`]: insertion-ordered JSON printing in Python's `json.dumps` layout.

pub mod h3_accounts;
pub mod h3_close_base_second;
pub mod h3_close_eleventh_thirteenth;
pub mod h3_close_fourteen;
pub mod h3_close_ninth_tenth;
pub mod h3_close_seventeen_family;
pub mod h3_close_sixteenth;
pub mod h3_close_twentyfifth;
pub mod mirror_models;
pub mod mutations;
pub mod oq05_regime4;
pub mod pyjson;
pub mod zero_equivalence_models;
