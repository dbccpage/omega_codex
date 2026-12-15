use crate::obstruction_engine::operators::transforms::transform_not::NotTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NotAdmissibilityViolation {
    // NotTransform is parameterless and self-inverse — no structural violations.
}

/// Explicit validator for NotTransform structural admissibility.
/// Parameterless bitwise NOT involution on 8-bit domain; always structurally admissible.
pub fn validate_not_structural_admissibility(
    _op: &NotTransform,
) -> Result<(), NotAdmissibilityViolation> {
    Ok(())
}
