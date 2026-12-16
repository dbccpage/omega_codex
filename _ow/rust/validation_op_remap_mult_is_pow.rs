// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_op_remap_mult_is_pow.rs bytes=616 sha256=13e27e4b8efd59ddb33993cc646e913df285958281c0bd20142f44baf93a57b4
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_op_remap_mult_is_pow.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_op_remap_mult_is_pow.rs bytes=601 sha256=cb64098819efc1689746ae57c2c940bd26e31332f04208ca6f69c76eaa221ff7
use crate::operators::transforms::transform_op_remap_mult_is_pow::OpRemapMultIsPowTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OpRemapMultIsPowAdmissibilityViolation {
    // OpRemapMultIsPowTransform is parameterless â€” no structural violations.
}

/// Explicit validator for OpRemapMultIsPowTransform structural admissibility.
/// Parameterless operator remap; always structurally admissible.
pub fn validate_op_remap_mult_is_pow_structural_admissibility(
    _op: &OpRemapMultIsPowTransform,
) -> Result<(), OpRemapMultIsPowAdmissibilityViolation> {
    Ok(())
}
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_op_remap_mult_is_pow.rs
