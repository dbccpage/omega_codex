//! Whether a query takes one value on a finite set of points.
//!
//! Port of `code/python/src/wdp/genesis_bridges/presentation_completion.py`
//! (omega_codex 7871113). No legacy code reused.

use super::core::{refuse, Outcome, RefusalCode};

/// Accepts iff `query` is constant on `points` (vacuously on no points).
pub fn relative_control_fiber_constant<P, V: PartialEq>(
    query: impl Fn(&P) -> V,
    points: &[P],
) -> Outcome<bool> {
    let mut vals = points.iter().map(query);
    if let Some(first) = vals.next() {
        if vals.any(|v| v != first) {
            return refuse(
                RefusalCode::CertificateMismatch,
                "Query is not fiber constant",
            );
        }
    }
    Ok(true)
}
