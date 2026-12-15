//! Loop structural properties.
//!
//! Pure accessor. Not a metric, not a functional,
//! not an observable, not part of descent.

use crate::obstruction_engine::types::string_topology::Loop;

/// Return ambient dimension of loop embedding.
/// Defined as dimension of first point (if present).
pub fn loop_dimension(loop_curve: &Loop) -> usize {
    loop_curve
        .points()
        .first()
        .map(|point| point.len())
        .unwrap_or(0)
}

#[deprecated(note = "Use loop_dimension; structural accessor only.")]
pub fn dimension(loop_curve: &Loop) -> usize {
    loop_dimension(loop_curve)
}
