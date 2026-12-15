use nalgebra::DVector;

/// Read-only diagnostic for the ℓ¹ norm of a supplied harmonic residual.
/// Canonical Φ₁ must come from solve_l1_hodge output.
pub struct PhiStructDiagnostic;

impl PhiStructDiagnostic {
    pub fn harmonic_l1_norm(harmonic_residuals: &DVector<f64>) -> f64 {
        harmonic_residuals.iter().map(|v| v.abs()).sum::<f64>()
    }
}
