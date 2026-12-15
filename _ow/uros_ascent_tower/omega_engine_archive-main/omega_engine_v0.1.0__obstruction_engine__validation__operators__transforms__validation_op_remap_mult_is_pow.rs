use crate::obstruction_engine::operators::transforms::transform_op_remap_mult_is_pow::OpRemapMultIsPowTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OpRemapMultIsPowAdmissibilityViolation {
    // OpRemapMultIsPowTransform is parameterless — no structural violations.
}

/// Explicit validator for OpRemapMultIsPowTransform structural admissibility.
/// Parameterless operator remap; always structurally admissible.
pub fn validate_op_remap_mult_is_pow_structural_admissibility(
    _op: &OpRemapMultIsPowTransform,
) -> Result<(), OpRemapMultIsPowAdmissibilityViolation> {
    Ok(())
}
