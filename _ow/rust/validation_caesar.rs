// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_caesar.rs bytes=808 sha256=7bdb923ae169fa11b4a33afcf73824968e874e10510f0d0b07065f08b04088c3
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_caesar.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_caesar.rs bytes=788 sha256=3fee49c98b2440fca3a765fc06d5bfd288392e159b0b0f923f1033dbf14ba176
use crate::operators::transforms::transform_caesar::CaesarTransform;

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
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_caesar.rs
