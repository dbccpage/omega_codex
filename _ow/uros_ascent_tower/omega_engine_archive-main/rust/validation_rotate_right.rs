// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_rotate_right.rs bytes=827 sha256=2ddd2486188dac2adf28533b7beff629795474ac4442a1a03d6ad5f1211e397a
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_rotate_right.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_rotate_right.rs bytes=807 sha256=2873526ec4de2f32a9fe4454a772eace1b1d09facc5905a92a9d4f096fe4014a
use crate::operators::transforms::transform_rotate_right::RotateRightTransform;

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
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_rotate_right.rs
