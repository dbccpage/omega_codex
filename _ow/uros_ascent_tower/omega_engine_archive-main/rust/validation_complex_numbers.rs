// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_complex_numbers.rs bytes=628 sha256=554b6497a4457f296484e76b0ecbc9434310d66475305380c7d55c7a7647037e
use crate::obstruction_engine::operators::transforms::transform_complex_numbers::ComplexConjugateTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ComplexConjugateAdmissibilityViolation {
    // ComplexConjugateTransform is parameterless and self-inverse — no structural violations.
}

/// Explicit validator for ComplexConjugateTransform structural admissibility.
/// Parameterless involution on C64; always structurally admissible.
pub fn validate_complex_conjugate_structural_admissibility(
    _op: &ComplexConjugateTransform,
) -> Result<(), ComplexConjugateAdmissibilityViolation> {
    Ok(())
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_complex_numbers.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_complex_numbers.rs bytes=613 sha256=2ef00738ca3724f0a5b3c9cff72ad32643a606bb0ad39b0325703af700bb3732
use crate::operators::transforms::transform_complex_numbers::ComplexConjugateTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ComplexConjugateAdmissibilityViolation {
    // ComplexConjugateTransform is parameterless and self-inverse â€” no structural violations.
}

/// Explicit validator for ComplexConjugateTransform structural admissibility.
/// Parameterless involution on C64; always structurally admissible.
pub fn validate_complex_conjugate_structural_admissibility(
    _op: &ComplexConjugateTransform,
) -> Result<(), ComplexConjugateAdmissibilityViolation> {
    Ok(())
}
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_complex_numbers.rs
