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
