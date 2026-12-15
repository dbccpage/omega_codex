use crate::obstruction_engine::operators::reducers::reducer_clip_dual::ClipDualReducer;

#[derive(Debug, Clone, PartialEq)]
pub enum ClipDualAdmissibilityViolation {
    /// lower > upper produces degenerate or undefined clamping behavior.
    InvertedBounds { lower: f64, upper: f64 },
    /// Non-finite bound (NaN or infinity) is inadmissible.
    NonFiniteLowerBound,
    /// Non-finite bound (NaN or infinity) is inadmissible.
    NonFiniteUpperBound,
    /// lower == upper collapses all values to a constant (degenerate).
    DegenerateCollapse { value: f64 },
}

/// Explicit validator for ClipDualReducer structural admissibility.
pub fn validate_clip_dual_structural_admissibility(
    op: &ClipDualReducer,
) -> Result<(), ClipDualAdmissibilityViolation> {
    if !op.lower.is_finite() {
        return Err(ClipDualAdmissibilityViolation::NonFiniteLowerBound);
    }
    if !op.upper.is_finite() {
        return Err(ClipDualAdmissibilityViolation::NonFiniteUpperBound);
    }
    if op.lower > op.upper {
        return Err(ClipDualAdmissibilityViolation::InvertedBounds {
            lower: op.lower,
            upper: op.upper,
        });
    }
    if (op.lower - op.upper).abs() < f64::EPSILON {
        return Err(ClipDualAdmissibilityViolation::DegenerateCollapse {
            value: op.lower,
        });
    }
    Ok(())
}
