// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__reducers__validation_clip_dual.rs bytes=1382 sha256=c6bf539d1e57ae6b7bad82a85a75f10a83f252c2fededdbf474af463fec5d11b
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__reducers__validation_clip_dual.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__reducers__validation_clip_dual.rs bytes=1362 sha256=212c60dbe3eba9b1f17d359dca835d9309ab8274409041bc1f8e5d0e78a13e16
use crate::operators::reducers::reducer_clip_dual::ClipDualReducer;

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
// --- end source: omega_engine_v0.0.1__validation__operators__reducers__validation_clip_dual.rs
