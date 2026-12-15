//! Quantum geometry observables.
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - reward
//! - search heuristics
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

use crate::obstruction_engine::observables::density::fidelity_observable;
use crate::obstruction_engine::types::density_matrix::DensityMatrix;

/// Diagnostic only: statistical speed (QFI-induced).
pub fn qfi_statistical_speed_observable(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    let f = fidelity_observable(a, b).unwrap_or(0.0);
    2.0 * f.sqrt().clamp(0.0, 1.0).acos()
}

/// Diagnostic only: Bures angle.
pub fn bures_angle_observable(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    let f = fidelity_observable(a, b).unwrap_or(0.0);
    f.sqrt().clamp(0.0, 1.0).acos()
}

#[deprecated(note = "Use *_observable; diagnostics only.")]
pub fn qfi_statistical_speed(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    qfi_statistical_speed_observable(a, b)
}

#[deprecated(note = "Use *_observable; diagnostics only.")]
pub fn bures_angle(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    bures_angle_observable(a, b)
}
