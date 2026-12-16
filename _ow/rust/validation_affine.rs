// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_affine.rs bytes=804 sha256=1054063daaded788e1728510d64f432b50eab3f241fadeb34fd7fa4d2d6bbdbd
use crate::obstruction_engine::operators::transforms::transform_affine::AffineTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AffineAdmissibilityViolation {
    /// Multiplier a == 1 and offset b == 0 produces degenerate identity transform.
    DegenerateIdentity,
    /// Multiplier a == 0 collapses all inputs to a constant (non-injective).
    ZeroMultiplier,
}

/// Explicit validator for AffineTransform structural admissibility.
pub fn validate_affine_structural_admissibility(
    op: &AffineTransform,
) -> Result<(), AffineAdmissibilityViolation> {
    if op.a == 1 && op.b == 0 {
        return Err(AffineAdmissibilityViolation::DegenerateIdentity);
    }
    if op.a == 0 {
        return Err(AffineAdmissibilityViolation::ZeroMultiplier);
    }
    Ok(())
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_affine.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_affine.rs bytes=784 sha256=9a3f5a48036301133774bc04d9a545b7aba1b9677207e64b573c2b37feac210e
use crate::operators::transforms::transform_affine::AffineTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AffineAdmissibilityViolation {
    /// Multiplier a == 1 and offset b == 0 produces degenerate identity transform.
    DegenerateIdentity,
    /// Multiplier a == 0 collapses all inputs to a constant (non-injective).
    ZeroMultiplier,
}

/// Explicit validator for AffineTransform structural admissibility.
pub fn validate_affine_structural_admissibility(
    op: &AffineTransform,
) -> Result<(), AffineAdmissibilityViolation> {
    if op.a == 1 && op.b == 0 {
        return Err(AffineAdmissibilityViolation::DegenerateIdentity);
    }
    if op.a == 0 {
        return Err(AffineAdmissibilityViolation::ZeroMultiplier);
    }
    Ok(())
}
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_affine.rs
