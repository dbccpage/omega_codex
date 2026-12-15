use crate::obstruction_engine::operators::transforms::transform_base2_to10::Base2To10Transform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Base2To10AdmissibilityViolation {
    // Base2To10Transform is parameterless — no structural violations possible.
}

/// Explicit validator for Base2To10Transform structural admissibility.
/// Parameterless radix conversion; always structurally admissible.
pub fn validate_base2_to10_structural_admissibility(
    _op: &Base2To10Transform,
) -> Result<(), Base2To10AdmissibilityViolation> {
    Ok(())
}
