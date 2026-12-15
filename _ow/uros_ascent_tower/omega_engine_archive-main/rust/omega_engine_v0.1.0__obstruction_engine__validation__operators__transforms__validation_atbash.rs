use crate::obstruction_engine::operators::transforms::transform_atbash::AtbashTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AtbashAdmissibilityViolation {
    // AtbashTransform is a parameterless involution — no structural violations possible.
}

/// Explicit validator for AtbashTransform structural admissibility.
/// Atbash is parameterless and self-inverse; always structurally admissible.
pub fn validate_atbash_structural_admissibility(
    _op: &AtbashTransform,
) -> Result<(), AtbashAdmissibilityViolation> {
    Ok(())
}
