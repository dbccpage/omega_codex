//! Least element of a non-empty list of exact costs.
//!
//! Port of `code/python/src/wdp/genesis_bridges/policy_adapter.py`
//! (omega_codex 7871113). No legacy code reused.
//!
//! The Python name `infimum_reindex_iff` is kept; the function returns the
//! minimum and checks no reindexing statement.

use num_rational::BigRational;

use super::core::{refuse, Outcome, RefusalCode};

/// `min(costs)`; refuses an empty list.
pub fn infimum_reindex_iff(costs: &[BigRational]) -> Outcome<BigRational> {
    match costs.iter().min() {
        Some(m) => Ok(m.clone()),
        None => refuse(RefusalCode::InvalidInput, "Costs cannot be empty"),
    }
}
