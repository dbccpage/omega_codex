use crate::obstruction_engine::operators::transforms::transform_reverse::ReverseTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReverseAdmissibilityViolation {
    // ReverseTransform is parameterless and self-inverse — no structural violations.
}

/// Explicit validator for ReverseTransform structural admissibility.
/// Parameterless string reversal involution; always structurally admissible.
pub fn validate_reverse_structural_admissibility(
    _op: &ReverseTransform,
) -> Result<(), ReverseAdmissibilityViolation> {
    Ok(())
}
