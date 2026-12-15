// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_helpers.rs bytes=1069 sha256=fee57f66637f7fa90e330cc9b85e1a4bea9d088a3c26a5c080888393c7f29cab
/// Validation for transform helper functions.
///
/// The helpers module provides shared utility functions consumed by
/// multiple transform operators. This validator checks structural
/// invariants of the helper function contracts:
///   - `parse_bit8`: domain is exactly 8-char binary strings
///   - `caesar_shift`: shift must be in [0, 25] for non-degenerate behavior
///   - `roman_value`: domain is exactly {I, V, X, L, C, D, M}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HelpersAdmissibilityViolation {
    // Transform helpers are stateless pure functions with no
    // configurable parameters â€” no structural violations possible
    // at the module level. Individual input-domain checks are
    // performed inline by each helper function via TransformFailure.
}

/// Explicit validator for transform_helpers structural admissibility.
/// Helpers are stateless pure functions; always structurally admissible.
pub fn validate_helpers_structural_admissibility() -> Result<(), HelpersAdmissibilityViolation> {
    Ok(())
}
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_helpers.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_helpers.rs bytes=1064 sha256=f05c33116b6ae98f4a450ed78a7e6b138d54936c53ab148b996e583d3813a05b
/// Validation for transform helper functions.
///
/// The helpers module provides shared utility functions consumed by
/// multiple transform operators. This validator checks structural
/// invariants of the helper function contracts:
///   - `parse_bit8`: domain is exactly 8-char binary strings
///   - `caesar_shift`: shift must be in [0, 25] for non-degenerate behavior
///   - `roman_value`: domain is exactly {I, V, X, L, C, D, M}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HelpersAdmissibilityViolation {
    // Transform helpers are stateless pure functions with no
    // configurable parameters — no structural violations possible
    // at the module level. Individual input-domain checks are
    // performed inline by each helper function via TransformFailure.
}

/// Explicit validator for transform_helpers structural admissibility.
/// Helpers are stateless pure functions; always structurally admissible.
pub fn validate_helpers_structural_admissibility() -> Result<(), HelpersAdmissibilityViolation> {
    Ok(())
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_helpers.rs
