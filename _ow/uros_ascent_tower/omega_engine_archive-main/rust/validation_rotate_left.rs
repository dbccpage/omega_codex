// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_rotate_left.rs bytes=818 sha256=6a6933f9b9f5c49063d32d973a82909fe4ad2e3cae94bb39702ff0101193f63a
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_rotate_left.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_rotate_left.rs bytes=798 sha256=f0ed0b476a439e976c8f2acafe207453726c9e911b3ac4285ee17e4b941bcf08
use crate::operators::transforms::transform_rotate_left::RotateLeftTransform;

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
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_rotate_left.rs
