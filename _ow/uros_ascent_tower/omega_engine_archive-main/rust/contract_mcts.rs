//! # Structural Expansion Contract — State Expansion Interface
//!
//! ## Classification: **Engine algebra**
//!
//! This trait defines the state-space expansion interface consumed by
//! the structural expansion engine (`search_mcts_everett_a20`, `search_mcts_scheduler`).
//!
//! This is NOT an operator-core contract. It is an **Engine-facing spec**:
//! - `generate_futures` is explicit state-space branching
//! - `gamma_splice` is combinatorial state synthesis
//!
//! Both are multi-valued (returning `Vec`), deterministic, and non-unary.
//! Probabilities have been stripped — expansion is purely structural.
//!
//! ## Invariants
//! - Generated states must be well-formed `TowerState` instances
//! - `gamma_splice` must be associative over child ordering (operadic coherence)
//!
//! ## Live callers
//! - `generators/mcts/search_mcts_everett_a20.rs` (implements + uses)
//! - `generators/mcts/search_mcts_scheduler.rs` (generic over this trait)

use crate::obstruction_engine::types::TowerState;

/// State-space expansion interface for structural exploration.
///
/// Produces future states from a current state.
/// This is an Engine-layer spec, not an operator-core contract.
/// MUST NOT assign probabilities, rankings, or biased orderings.
pub trait OperadicMarkovCoalgebra {
    type State;

    /// Expand current state into candidate futures (purely structural).
    fn generate_futures(&self, current: &Self::State) -> Vec<Self::State>;

    /// Splice multiple child states into composite states.
    /// Must be associative over child ordering (operadic coherence).
    fn gamma_splice(&self, child_states: &[&Self::State]) -> Vec<Self::State>;
}

/// Constraint alias: `OperadicMarkovCoalgebra` bound to `TowerState`.
pub trait TowerCoalgebra: OperadicMarkovCoalgebra<State = TowerState> {}

impl<T> TowerCoalgebra for T where T: OperadicMarkovCoalgebra<State = TowerState> {}
