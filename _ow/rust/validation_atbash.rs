// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_atbash.rs bytes=562 sha256=32866ba3b76a2ae6f389b1c7d9e6ccebccc158723ed6f0dd45299a5b8788df7b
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_atbash.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_atbash.rs bytes=547 sha256=79cc0e5e73d093ebac719b6b2dc1e3d114b88342a57635615ed354454f82a977
use crate::operators::transforms::transform_atbash::AtbashTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AtbashAdmissibilityViolation {
    // AtbashTransform is a parameterless involution â€” no structural violations possible.
}

/// Explicit validator for AtbashTransform structural admissibility.
/// Atbash is parameterless and self-inverse; always structurally admissible.
pub fn validate_atbash_structural_admissibility(
    _op: &AtbashTransform,
) -> Result<(), AtbashAdmissibilityViolation> {
    Ok(())
}
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_atbash.rs
