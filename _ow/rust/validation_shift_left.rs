// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_shift_left.rs bytes=817 sha256=c96db82fdca82ac673cab626928879ae564df914b8ecdfc926aec3ef69e16873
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_shift_left.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_shift_left.rs bytes=797 sha256=0fc311bfebd34139abd71744865fd1a092490a655904ebe2959f644931cca00b
use crate::operators::transforms::transform_shift_left::ShiftLeftTransform;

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
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_shift_left.rs
