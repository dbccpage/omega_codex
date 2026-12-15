use crate::obstruction_engine::operators::transforms::transform_shift_right::ShiftRightTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ShiftRightAdmissibilityViolation {
    /// Shift of 0 produces degenerate identity transform.
    DegenerateIdentityShift,
    /// Shift >= 8 zeroes out all bits on u8 domain (lossy collapse).
    ShiftExceedsBitWidth,
}

/// Explicit validator for ShiftRightTransform structural admissibility.
pub fn validate_shift_right_structural_admissibility(
    op: &ShiftRightTransform,
) -> Result<(), ShiftRightAdmissibilityViolation> {
    if op.shift == 0 {
        return Err(ShiftRightAdmissibilityViolation::DegenerateIdentityShift);
    }
    if op.shift >= 8 {
        return Err(ShiftRightAdmissibilityViolation::ShiftExceedsBitWidth);
    }
    Ok(())
}
