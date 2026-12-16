// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_caesar_reverse.rs bytes=899 sha256=dad0195779ed5bafb080469ee9722bac65b66a7a25f489dfa6d70804feccf965
use crate::obstruction_engine::operators::transforms::transform_caesar_reverse::CaesarReverseTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CaesarReverseAdmissibilityViolation {
    /// Shift of 0 reduces the transform to a pure reverse (not a caesar-reverse composition).
    DegenerateZeroShift,
    /// Shift of 26 (or multiples) makes the caesar component an identity.
    ShiftModuloIdentity,
}

/// Explicit validator for CaesarReverseTransform structural admissibility.
pub fn validate_caesar_reverse_structural_admissibility(
    op: &CaesarReverseTransform,
) -> Result<(), CaesarReverseAdmissibilityViolation> {
    if op.shift == 0 {
        return Err(CaesarReverseAdmissibilityViolation::DegenerateZeroShift);
    }
    if op.shift.rem_euclid(26) == 0 {
        return Err(CaesarReverseAdmissibilityViolation::ShiftModuloIdentity);
    }
    Ok(())
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_caesar_reverse.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_caesar_reverse.rs bytes=879 sha256=7e665af5f65333455d5bb2927eb872f2a43d600830294f9dada54382f4d020ca
use crate::operators::transforms::transform_caesar_reverse::CaesarReverseTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CaesarReverseAdmissibilityViolation {
    /// Shift of 0 reduces the transform to a pure reverse (not a caesar-reverse composition).
    DegenerateZeroShift,
    /// Shift of 26 (or multiples) makes the caesar component an identity.
    ShiftModuloIdentity,
}

/// Explicit validator for CaesarReverseTransform structural admissibility.
pub fn validate_caesar_reverse_structural_admissibility(
    op: &CaesarReverseTransform,
) -> Result<(), CaesarReverseAdmissibilityViolation> {
    if op.shift == 0 {
        return Err(CaesarReverseAdmissibilityViolation::DegenerateZeroShift);
    }
    if op.shift.rem_euclid(26) == 0 {
        return Err(CaesarReverseAdmissibilityViolation::ShiftModuloIdentity);
    }
    Ok(())
}
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_caesar_reverse.rs
