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
