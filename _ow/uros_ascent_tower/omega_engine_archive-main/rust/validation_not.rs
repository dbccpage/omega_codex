// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_not.rs bytes=545 sha256=74aa8ed9a539acf24eef3d7806b947645b1aaeea42e3ea5d4bdfe93fcf97b0e0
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_not.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_not.rs bytes=530 sha256=b4947adaf35f5855a2f38287274bb7cb1c228b643327febbaf242ae917490099
use crate::operators::transforms::transform_not::NotTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NotAdmissibilityViolation {
    // NotTransform is parameterless and self-inverse â€” no structural violations.
}

/// Explicit validator for NotTransform structural admissibility.
/// Parameterless bitwise NOT involution on 8-bit domain; always structurally admissible.
pub fn validate_not_structural_admissibility(
    _op: &NotTransform,
) -> Result<(), NotAdmissibilityViolation> {
    Ok(())
}
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_not.rs
