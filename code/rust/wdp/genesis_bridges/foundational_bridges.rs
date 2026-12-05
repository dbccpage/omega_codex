//! Inequality of two marks.
//!
//! Port of `code/python/src/wdp/genesis_bridges/foundational_bridges.py`
//! (omega_codex 7871113). No legacy code reused.

use super::core::{refuse, Outcome, RefusalCode};

/// Accepts iff `mark1 != mark2`.
pub fn inscription_distinct_marks_apart<T: PartialEq + ?Sized>(
    mark1: &T,
    mark2: &T,
) -> Outcome<bool> {
    if mark1 == mark2 {
        return refuse(RefusalCode::CertificateMismatch, "Marks are identical");
    }
    Ok(true)
}
