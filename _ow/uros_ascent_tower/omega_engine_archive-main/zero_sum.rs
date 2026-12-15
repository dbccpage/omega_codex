use crate::obstruction_engine::types::zero_sum_types::ZeroSumCoordinateState21;

/// Epsilon used by zero-sum diagnostic. Diagnostic only —
/// MUST NOT be used as an acceptance gate or decision threshold.
pub const ZERO_SUM_EPS_DIAGNOSTIC: f64 = 1e-12;

/// Diagnostic residual: |Σ coordinates|.
/// Returns the raw magnitude — NOT a boolean verdict.
/// MUST NOT be used for candidate acceptance, ranking, or descent.
pub fn zero_sum_residual_observable(state: &ZeroSumCoordinateState21) -> f64 {
    let sum: f64 = state.coordinates.iter().sum();
    sum.abs()
}

#[deprecated(note = "Use zero_sum_residual_observable; returns raw residual instead of boolean.")]
pub fn check_zero_sum_invariant(state: &ZeroSumCoordinateState21) -> bool {
    zero_sum_residual_observable(state) < ZERO_SUM_EPS_DIAGNOSTIC
}

#[deprecated(note = "Use zero_sum_residual_observable; diagnostic only.")]
pub fn is_valid(state: &ZeroSumCoordinateState21) -> bool {
    zero_sum_residual_observable(state) < ZERO_SUM_EPS_DIAGNOSTIC
}
