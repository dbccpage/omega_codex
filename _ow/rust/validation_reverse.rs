// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_reverse.rs bytes=565 sha256=8c0ddbc9ec437bb7ebec3aa32c6937625b336da4ac3fb5a017b7dd498cb18296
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_reverse.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_reverse.rs bytes=550 sha256=f5e94c90da79438c9a2bd40433eb2ae38ce43b08ca1867e9ab23717079f38d53
use crate::operators::transforms::transform_reverse::ReverseTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReverseAdmissibilityViolation {
    // ReverseTransform is parameterless and self-inverse â€” no structural violations.
}

/// Explicit validator for ReverseTransform structural admissibility.
/// Parameterless string reversal involution; always structurally admissible.
pub fn validate_reverse_structural_admissibility(
    _op: &ReverseTransform,
) -> Result<(), ReverseAdmissibilityViolation> {
    Ok(())
}
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_reverse.rs
