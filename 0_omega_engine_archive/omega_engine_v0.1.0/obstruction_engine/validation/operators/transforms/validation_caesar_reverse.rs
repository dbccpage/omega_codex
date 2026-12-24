use crate::obstruction_engine::operators::transforms::transform_caesar_reverse::CaesarReverseTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CaesarReverseAdmissibilityViolation {
    /// Shift of 0 reduces the transform to a pure reverse (not a caesar-reverse composition).
    DegenerateZeroShift,
    /// Shift of 26 (or multiples) makes the caesar component an identity.
    ShiftModuloIdentity,
}

/// Explicit validator for CaesarReverseTransform structural admissibility.
pub fn validate_caesar_reverse_structural_admissibility(
    op: &CaesarReverseTransform,
) -> Result<(), CaesarReverseAdmissibilityViolation> {
    if op.shift == 0 {
        return Err(CaesarReverseAdmissibilityViolation::DegenerateZeroShift);
    }
    if op.shift.rem_euclid(26) == 0 {
        return Err(CaesarReverseAdmissibilityViolation::ShiftModuloIdentity);
    }
    Ok(())
}
