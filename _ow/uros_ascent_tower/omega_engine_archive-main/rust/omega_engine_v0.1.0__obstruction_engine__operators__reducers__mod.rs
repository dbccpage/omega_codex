//! # Reducer Operators
//!
//! A Reducer is a pure 1-op, structure-reducing, idempotent morphism.
//! It MUST satisfy:
//! - `dim(r(x)) ≤ dim(x)` — dimension non-increasing
//! - `support(r(x)) ≤ support(x)` — support non-increasing
//! - `r(r(x)) = r(x)` — idempotent
//!
//! These are retractions in the Category of Obstructions.

use crate::obstruction_engine::types::failure_reducer::ReducerFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

// pub mod reducer;
pub mod reducer_clip_dual;
pub mod reducer_h1;
// pub mod reducer_solver_l1_projector;
// pub mod reducer_observables;
pub mod reducer_partial_trace;
// pub mod reducer_partition;
pub mod reducer_support_predicates;
// pub mod reducer_synthesis_generate;
// pub mod reducer_threshold;
// pub mod reducer_tqc_optimization;
// pub mod reducer_series_truncate;

/// A Reducer operator: structure-reducing, idempotent.
///
/// ## Algebraic contract
///
/// - Reduces `VectorSpace` dimension or support
/// - Idempotent: `r ∘ r = r` (applying twice = applying once)
/// - Φ-non-increasing: `Φ(r(x)) ≤ Φ(x)`
pub trait ReducerOp: Send + Sync {
    /// Human-readable name of this reducer.
    fn name(&self) -> &'static str;

    /// Apply the reducer to an input value.
    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, ReducerFailure>;

    /// Law witness: is this reducer idempotent?
    /// Default returns true — concrete impls should override with real checks.
    fn is_idempotent(&self) -> bool {
        true
    }

    /// Law witness: does this reducer reduce support?
    /// Default returns true — concrete impls should override.
    fn reduces_support(&self) -> bool {
        true
    }
}

/// Registry of admitted reducers. Returns all known reducer instances.
pub fn admitted_reducers() -> Vec<Box<dyn ReducerOp>> {
    Vec::new()
}
