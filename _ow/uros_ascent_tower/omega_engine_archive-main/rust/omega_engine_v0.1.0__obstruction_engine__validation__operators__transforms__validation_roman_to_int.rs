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
