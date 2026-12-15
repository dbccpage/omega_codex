//! Hodge diagnostics.
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - reward
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

/// Diagnostic only: L1 magnitude of harmonic component.
///
/// ⚠️ NOT equivalent to Φ₁. Φ₁ is computed via `solve_l1_hodge`
/// in the canonical solver. This observable computes a similar
/// quantity but MUST NOT be substituted for Φ₁ in acceptance checks.
/// MUST NOT be used for candidate acceptance, ranking, or descent.
pub fn harmonic_l1_observable(harmonic: &[f64]) -> f64 {
    harmonic.iter().map(|h| h.abs()).sum()
}

/// Diagnostic only: sparsity count.
pub fn harmonic_sparsity_observable(harmonic: &[f64]) -> usize {
    harmonic.iter().filter(|h| h.abs() > 1e-10).count()
}

#[deprecated(note = "Use harmonic_l1_observable; not Φ₁.")]
pub fn compute_phi(_: &[f64]) -> f64 {
    0.0
}

#[deprecated(note = "Use harmonic_sparsity_observable; diagnostics only.")]
pub fn compute_sparsity(harmonic: &[f64]) -> usize {
    harmonic_sparsity_observable(harmonic)
}
