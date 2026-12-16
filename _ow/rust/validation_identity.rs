// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_identity.rs bytes=673 sha256=0cd1b5b77c7fb0c4eed0b3f959113cd1a00de17e0fd1cd5f3e998b507d1ea518
use crate::obstruction_engine::engine::action_identity::IdentityTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IdentityAdmissibilityViolation {
    // IdentityTransform is inherently degenerate by design —
    // it exists as the canonical identity morphism for composition testing.
    // No structural violations beyond its intentional role.
}

/// Explicit validator for IdentityTransform structural admissibility.
/// The identity transform is intentionally the unit element; always admissible.
pub fn validate_identity_structural_admissibility(
    _op: &IdentityTransform,
) -> Result<(), IdentityAdmissibilityViolation> {
    Ok(())
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_identity.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_identity.rs bytes=658 sha256=080becb0988fba976e99d1c0285d3f52976f6976aabec2ca5818e8bbd618f40c
use crate::engine::action_identity::IdentityTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IdentityAdmissibilityViolation {
    // IdentityTransform is inherently degenerate by design â€”
    // it exists as the canonical identity morphism for composition testing.
    // No structural violations beyond its intentional role.
}

/// Explicit validator for IdentityTransform structural admissibility.
/// The identity transform is intentionally the unit element; always admissible.
pub fn validate_identity_structural_admissibility(
    _op: &IdentityTransform,
) -> Result<(), IdentityAdmissibilityViolation> {
    Ok(())
}
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_identity.rs
