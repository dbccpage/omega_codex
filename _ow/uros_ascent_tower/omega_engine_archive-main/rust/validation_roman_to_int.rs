// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_roman_to_int.rs bytes=570 sha256=9b15afc81034bf95ec37e9dc5a28d55dbc24ed13dca63ed1d7a60d0ca8cd6495
use crate::obstruction_engine::operators::transforms::transform_roman_to_int::RomanToIntTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RomanToIntAdmissibilityViolation {
    // RomanToIntTransform is parameterless — no structural violations.
}

/// Explicit validator for RomanToIntTransform structural admissibility.
/// Parameterless roman numeral parser; always structurally admissible.
pub fn validate_roman_to_int_structural_admissibility(
    _op: &RomanToIntTransform,
) -> Result<(), RomanToIntAdmissibilityViolation> {
    Ok(())
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_roman_to_int.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_roman_to_int.rs bytes=555 sha256=e0cedc18f7bfe51382065021cf547349746042ecfd9c6dc8c056ab0cc36503d3
use crate::operators::transforms::transform_roman_to_int::RomanToIntTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RomanToIntAdmissibilityViolation {
    // RomanToIntTransform is parameterless â€” no structural violations.
}

/// Explicit validator for RomanToIntTransform structural admissibility.
/// Parameterless roman numeral parser; always structurally admissible.
pub fn validate_roman_to_int_structural_admissibility(
    _op: &RomanToIntTransform,
) -> Result<(), RomanToIntAdmissibilityViolation> {
    Ok(())
}
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_roman_to_int.rs
