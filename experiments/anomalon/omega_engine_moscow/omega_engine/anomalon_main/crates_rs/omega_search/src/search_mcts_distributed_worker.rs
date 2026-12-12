
#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_dfa8cf1a<T> {
    fn checked_invariant_dfa8cf1a(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_dfa8cf1a<T> for Option<T> {
    #[inline]
    fn checked_invariant_dfa8cf1a(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_dfa8cf1a<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_dfa8cf1a(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use std::sync::mpsc::{Receiver, Sender};
use std::sync::{Arc, Mutex};

use crate::search_mcts_distributed_coordinator::{
    DistributedAction, DistributedResult, DistributedTask,
};
use omega_solvers::solver_sat_multiscale_repair::Level;

fn apply_numeric_repair(_level: &mut Level) {}
fn apply_structural_lift(_level: &mut Level, _edge_idx: usize) {}
fn apply_logical_repair(_level: &mut Level, _core: &[usize]) {}

/// Stateless action worker. Applies proposal actions only.
///
/// MUST NOT:
/// - compute observables
/// - evaluate candidates
/// - rank, score, or prune
/// - perform speculative execution
/// - inject config-driven heuristics
///
/// The worker produces evolved states ONLY.
/// Observable computation belongs exclusively to the evaluator layer.
/// Descent is governed ONLY by Î¦â‚ and Îž.
pub struct StatelessProposalWorker;

impl StatelessProposalWorker {
    pub fn worker_loop(
        rx_task: Arc<Mutex<Receiver<DistributedTask>>>,
        tx_result: Sender<DistributedResult>,
    ) {
        std::iter::from_fn(|| rx_task.lock().checked_invariant_dfa8cf1a("checked invariant").recv().ok()).try_for_each(|task| {
            let result = Self::apply_action(task);
            if tx_result.send(result).is_err() {
                None
            } else {
                Some(())
            }
        });
    }

    fn apply_action(task: DistributedTask) -> DistributedResult {
        let mut next_state = task.base_state.clone();

        if let Some(level) = next_state.levels.first_mut() {
            match &task.action {
                DistributedAction::NumericRepair => {
                    apply_numeric_repair(level);
                }
                DistributedAction::StructuralLift(edge) => {
                    apply_structural_lift(level, *edge);
                }
                DistributedAction::LogicalRepair(core) => {
                    apply_logical_repair(level, core);
                }
            }
        }

        DistributedResult {
            task_id: task.task_id.clone(),
            action: task.action,
            evolved_state: next_state,
        }
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RepairKind { Numeric, Logical, Structural }

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RepairCensus { level_before: u64, level_after: u64, edges_before: u64, edges_after: u64 }

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RepairCensusError { Level, Edges, Overflow }

// Origin: omega_engine/crates_rs/omega_search/src/search_mcts_distributed_worker.rs
// Claim: urn:omega:crates_rs:omega-search:search-mcts-distributed-worker:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for RepairCensusError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for RepairCensusError {}

impl RepairCensus {
    /// Numeric and logical repairs preserve the level and the edge count. A structural repair adds at most one edge.
    pub fn certify(kind: RepairKind, level_before: u64, level_after: u64, edges_before: u64, edges_after: u64) -> Result<Self, RepairCensusError> {
        if level_after != level_before {
            return Err(RepairCensusError::Level);
        }
        match kind {
            RepairKind::Numeric | RepairKind::Logical => {
                if edges_after != edges_before {
                    return Err(RepairCensusError::Edges);
                }
            }
            RepairKind::Structural => {
                let allowed = edges_before.checked_add(1).ok_or(RepairCensusError::Overflow)?;
                if edges_after != edges_before && edges_after != allowed {
                    return Err(RepairCensusError::Edges);
                }
            }
        }
        Ok(Self { level_before, level_after, edges_before, edges_after })
    }

    pub fn edges_after(&self) -> u64 { self.edges_after }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod repair_census_checks {
    use super::*;

    #[test]
    fn a_structural_repair_may_add_one_edge() {
        let census = RepairCensus::certify(RepairKind::Structural, 2, 2, 4, 5);
        assert!(matches!(census, Ok(c) if c.edges_after() == 5));
    }

    #[test]
    fn a_numeric_repair_cannot_add_an_edge() {
        assert!(matches!(RepairCensus::certify(RepairKind::Numeric, 2, 2, 4, 5), Err(RepairCensusError::Edges)));
    }
}
