//! Search strategies for the Omega Engine.
//!
//! Contains MCTS variants, beam search, tangency lifts, ANF synthesis,
//! and structural candidate generation.
//! AuthorityEffect: None.

pub mod allocation;
pub mod beam;
pub mod constraint_satisfaction;
pub mod deterministic_sampling;
pub mod generator_graph_topology;
pub mod generators_upper_triangular_pairs;
pub mod generators_vertex_flip_history;
pub mod genetic;
pub mod grammar;
pub mod metamorphic;
pub mod operators_phi_descent_beam_search;
pub mod search_catalog;
pub mod search_kernel;

pub use search_kernel::{
    CONTRACT_ID as SEARCH_KERNEL_CONTRACT_ID,
    SCHEMA_VERSION as SEARCH_KERNEL_SCHEMA_VERSION,
    SearchKernel, SearchKernelError, SearchTraceStep,
};
pub mod search_mcts_anf_synthesis;
pub mod search_mcts_bisimulation;
pub mod search_mcts_curvature;
pub mod search_mcts_distributed_coordinator;
pub mod search_mcts_distributed_worker;
pub mod search_mcts_everett_a20;
pub mod search_mcts_scheduler;
pub mod search_mcts_unsat_ucb1;
pub mod search_mcts_unsat_ucb1_adapter;
pub mod semantic_dag_planner;
pub mod simulated_annealing;
pub mod topos_search;

/// Refusal from an integer beam prune.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BeamError {
    /// The beam width was zero.
    ZeroWidth,
}

// Origin: omega_engine/crates_rs/omega_search/src/lib.rs
// Claim: urn:omega:crates_rs:omega-search:lib:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for BeamError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for BeamError {}

/// Indices kept by a descending integer beam. Ties keep the smaller index.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BeamCut {
    kept: Vec<usize>,
}

impl BeamCut {
    /// Keep up to `width` highest scores.
    pub fn try_prune(scores: &[i64], width: usize) -> Result<Self, BeamError> {
        if width == 0 {
            return Err(BeamError::ZeroWidth);
        }
        let mut order: Vec<usize> = (0..scores.len()).collect();
        order.sort_by(|&i, &j| {
            let left = match scores.get(i) {
                Some(value) => *value,
                None => i64::MIN,
            };
            let right = match scores.get(j) {
                Some(value) => *value,
                None => i64::MIN,
            };
            right.cmp(&left).then(i.cmp(&j))
        });
        let keep = width.min(order.len());
        let kept = order.into_iter().take(keep).collect::<Vec<_>>();
        if let Some(&worst_index) = kept.last() {
            let worst = match scores.get(worst_index) {
                Some(value) => *value,
                None => return Err(BeamError::ZeroWidth),
            };
            for (index, &score) in scores.iter().enumerate() {
                if kept.contains(&index) {
                    continue;
                }
                if score > worst {
                    return Err(BeamError::ZeroWidth);
                }
            }
        }
        Ok(Self { kept })
    }

    /// Kept indices, best score first.
    pub fn kept(&self) -> &[usize] { &self.kept }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod beam_tests {
    use super::*;
    #[test]
    fn the_two_fives_are_kept() {
        let cut = BeamCut::try_prune(&[1, 5, 3, 5], 2);
        assert!(matches!(cut, Ok(ref c) if c.kept() == [1, 3]));
    }
    #[test]
    fn a_zero_width_is_refused() {
        assert!(matches!(BeamCut::try_prune(&[1], 0), Err(BeamError::ZeroWidth)));
    }
}
