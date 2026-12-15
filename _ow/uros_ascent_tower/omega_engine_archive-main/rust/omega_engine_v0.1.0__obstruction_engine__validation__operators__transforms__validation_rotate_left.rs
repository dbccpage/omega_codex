use crate::obstruction_engine::operators::transforms::transform_rotate_left::RotateLeftTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RotateLeftAdmissibilityViolation {
    /// Shift of 0 produces degenerate identity transform.
    DegenerateIdentityShift,
    /// Shift >= 8 is equivalent to shift mod 8 on u8 domain.
    ShiftExceedsBitWidth,
}

/// Explicit validator for RotateLeftTransform structural admissibility.
pub fn validate_rotate_left_structural_admissibility(
    op: &RotateLeftTransform,
) -> Result<(), RotateLeftAdmissibilityViolation> {
    if op.shift == 0 {
        return Err(RotateLeftAdmissibilityViolation::DegenerateIdentityShift);
    }
    if op.shift >= 8 {
        return Err(RotateLeftAdmissibilityViolation::ShiftExceedsBitWidth);
    }
    Ok(())
}
