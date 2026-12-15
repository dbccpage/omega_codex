use crate::obstruction_engine::operators::transforms::transform_rotate_right::RotateRightTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RotateRightAdmissibilityViolation {
    /// Shift of 0 produces degenerate identity transform.
    DegenerateIdentityShift,
    /// Shift >= 8 is equivalent to shift mod 8 on u8 domain.
    ShiftExceedsBitWidth,
}

/// Explicit validator for RotateRightTransform structural admissibility.
pub fn validate_rotate_right_structural_admissibility(
    op: &RotateRightTransform,
) -> Result<(), RotateRightAdmissibilityViolation> {
    if op.shift == 0 {
        return Err(RotateRightAdmissibilityViolation::DegenerateIdentityShift);
    }
    if op.shift >= 8 {
        return Err(RotateRightAdmissibilityViolation::ShiftExceedsBitWidth);
    }
    Ok(())
}
