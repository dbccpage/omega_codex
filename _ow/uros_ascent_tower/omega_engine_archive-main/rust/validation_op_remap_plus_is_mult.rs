// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_op_remap_plus_is_mult.rs bytes=624 sha256=9cb14ea47cee5c8fb5a7fb5aeba3002de0ff07c30ef5ac81754fb87e66cc5b41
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_op_remap_plus_is_mult.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_op_remap_plus_is_mult.rs bytes=609 sha256=dfff824e892d73541b5035ead06f16ce332ee2d937b3bdb4cf4bb365a6236736
use crate::operators::transforms::transform_op_remap_plus_is_mult::OpRemapPlusIsMultTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OpRemapPlusIsMultAdmissibilityViolation {
    // OpRemapPlusIsMultTransform is parameterless â€” no structural violations.
}

/// Explicit validator for OpRemapPlusIsMultTransform structural admissibility.
/// Parameterless operator remap; always structurally admissible.
pub fn validate_op_remap_plus_is_mult_structural_admissibility(
    _op: &OpRemapPlusIsMultTransform,
) -> Result<(), OpRemapPlusIsMultAdmissibilityViolation> {
    Ok(())
}
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_op_remap_plus_is_mult.rs
