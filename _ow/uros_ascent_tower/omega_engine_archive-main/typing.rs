//! Morphism typing validation.
//!
//! Enforces composability constraints in a morphism chain.
//! Pure structural validation — not a metric, not a functional,
//! not part of descent.

use crate::obstruction_engine::types::math_notation::MathNotation;

/// Validate that a sequence of morphisms composes correctly.
///
/// Ensures:
///   target(fᵢ) = source(fᵢ₊₁)
pub fn validate_composable_chain(notation: &MathNotation) -> Result<(), String> {
    for window in notation.arrows.windows(2) {
        if window[0].target != window[1].source {
            return Err(format!(
                "Type mismatch: {} outputs '{}' but {} expects '{}'",
                window[0].name, window[0].target, window[1].name, window[1].source
            ));
        }
    }
    Ok(())
}

#[deprecated(note = "Use validate_composable_chain; structural only.")]
pub fn validate_morphism_chain(notation: &MathNotation) -> Result<(), String> {
    validate_composable_chain(notation)
}
