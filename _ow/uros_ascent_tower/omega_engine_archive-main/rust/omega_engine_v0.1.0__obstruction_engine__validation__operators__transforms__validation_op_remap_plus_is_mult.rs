use crate::obstruction_engine::operators::transforms::transform_op_remap_plus_is_mult::OpRemapPlusIsMultTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OpRemapPlusIsMultAdmissibilityViolation {
    // OpRemapPlusIsMultTransform is parameterless — no structural violations.
}

/// Explicit validator for OpRemapPlusIsMultTransform structural admissibility.
/// Parameterless operator remap; always structurally admissible.
pub fn validate_op_remap_plus_is_mult_structural_admissibility(
    _op: &OpRemapPlusIsMultTransform,
) -> Result<(), OpRemapPlusIsMultAdmissibilityViolation> {
    Ok(())
}
