use crate::obstruction_engine::operators::transforms::transform_shift_left::ShiftLeftTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ShiftLeftAdmissibilityViolation {
    /// Shift of 0 produces degenerate identity transform.
    DegenerateIdentityShift,
    /// Shift >= 8 zeroes out all bits on u8 domain (lossy collapse).
    ShiftExceedsBitWidth,
}

/// Explicit validator for ShiftLeftTransform structural admissibility.
pub fn validate_shift_left_structural_admissibility(
    op: &ShiftLeftTransform,
) -> Result<(), ShiftLeftAdmissibilityViolation> {
    if op.shift == 0 {
        return Err(ShiftLeftAdmissibilityViolation::DegenerateIdentityShift);
    }
    if op.shift >= 8 {
        return Err(ShiftLeftAdmissibilityViolation::ShiftExceedsBitWidth);
    }
    Ok(())
}
