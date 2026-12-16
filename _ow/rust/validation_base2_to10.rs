// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_base2_to10.rs bytes=565 sha256=cf1557af49b6698601ab997d9593f26a2cef7af3cb5b1c4f1adead7d07a7214f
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_base2_to10.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_base2_to10.rs bytes=550 sha256=15c8b899e8aebb0b3adc017a4998352a8089fc9d7d72e740d2d9c8b1b73a6942
use crate::operators::transforms::transform_base2_to10::Base2To10Transform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Base2To10AdmissibilityViolation {
    // Base2To10Transform is parameterless â€” no structural violations possible.
}

/// Explicit validator for Base2To10Transform structural admissibility.
/// Parameterless radix conversion; always structurally admissible.
pub fn validate_base2_to10_structural_admissibility(
    _op: &Base2To10Transform,
) -> Result<(), Base2To10AdmissibilityViolation> {
    Ok(())
}
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_base2_to10.rs
