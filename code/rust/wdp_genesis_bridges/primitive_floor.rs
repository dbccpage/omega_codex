//! Inequality of two endpoints.
//!
//! Port of `code/python/src/wdp/genesis_bridges/primitive_floor.py`
//! (omega_codex 7871113). No legacy code reused.

use super::core::{refuse, Outcome, RefusalCode};

/// Accepts iff `u != v`.
pub fn endpoints_apart<T: PartialEq + ?Sized>(u: &T, v: &T) -> Outcome<bool> {
    if u == v {
        return refuse(
            RefusalCode::CertificateMismatch,
            "Endpoints coincide (no cut on subsingleton)",
        );
    }
    Ok(true)
}
