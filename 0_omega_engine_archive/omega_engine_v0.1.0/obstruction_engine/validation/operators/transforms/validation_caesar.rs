use crate::obstruction_engine::operators::transforms::transform_caesar::CaesarTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CaesarAdmissibilityViolation {
    /// Shift of 0 produces degenerate identity transform.
    DegenerateIdentityShift,
    /// Shift of 26 (or multiples) is equivalent to identity on ASCII alpha.
    ShiftModuloIdentity,
}

/// Explicit validator for CaesarTransform structural admissibility.
pub fn validate_caesar_structural_admissibility(
    op: &CaesarTransform,
) -> Result<(), CaesarAdmissibilityViolation> {
    if op.shift == 0 {
        return Err(CaesarAdmissibilityViolation::DegenerateIdentityShift);
    }
    if op.shift.rem_euclid(26) == 0 {
        return Err(CaesarAdmissibilityViolation::ShiftModuloIdentity);
    }
    Ok(())
}
