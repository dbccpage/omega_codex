// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_shift_right.rs bytes=826 sha256=40b7ecb75d4b92b82bbcb0669683e14d57a25cdc47c0d64f79f8ade5b342db61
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_shift_right.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_shift_right.rs bytes=806 sha256=4d515c08a13cb1cb65cd7889691387db7afc1bc44d190229c8b90ecfa616a1f2
use crate::operators::transforms::transform_shift_right::ShiftRightTransform;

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
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_shift_right.rs
