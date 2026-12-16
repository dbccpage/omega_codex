// ═══════════════════════════════════════════════════════════════════
// Distributed Candidate Coordinator
// ═══════════════════════════════════════════════════════════════════
//
// Coordinator: schedules proposal jobs and collects evolved states.
//
// NOTE:
// This coordinator does NOT evaluate, rank, or prune candidates.
// Cache is structural deduplication only and MUST NOT influence
// search decisions. Generation must remain blind:
//   generator produces → evaluator judges.
//
// Consolidated: DistributedAction + CoordinatorState folded in.

use std::collections::hash_map::DefaultHasher;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::sync::mpsc::{channel, Receiver, Sender};
use std::sync::{Arc, Mutex};
use std::thread;

use serde::{Deserialize, Serialize};

use crate::obstruction_engine::searches::search_mcts_distributed_worker::StatelessProposalWorker;
use crate::obstruction_engine::types::alternating_projection_dtos::MultiScaleSystem;

// ═══════════════════════════════════════════════════════════════════
// Types (folded from search_mcts_distributed_action.rs +
//        search_mcts_distributed_coordinator_state.rs)
// ═══════════════════════════════════════════════════════════════════

/// The three action types for distributed candidate proposal.
/// - NumericRepair:     gradient-based L1 descent
/// - StructuralLift:    insert latent node at edge to absorb harmonic
/// - LogicalRepair:     SAT-core-guided constraint resolution
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum DistributedAction {
    NumericRepair,
    StructuralLift(usize),
    LogicalRepair(Vec<usize>),
}

#[derive(Debug, Clone)]
pub struct DistributedTask {
    pub task_id: String,
    pub base_state: MultiScaleSystem,
    pub action: DistributedAction,
}

/// Pure proposal result. Contains ONLY the evolved state and provenance.
/// Observables belong to the evaluator layer and MUST NOT travel with candidates.
#[derive(Debug, Clone)]
pub struct DistributedResult {
    pub task_id: String,
    pub action: DistributedAction,
    pub evolved_state: MultiScaleSystem,
}

pub(crate) fn hash_state(state: &MultiScaleSystem) -> u64 {
    let mut hasher = DefaultHasher::new();
    state.levels.len().hash(&mut hasher);
    state.maps.len().hash(&mut hasher);

    for level in &state.levels {
        level.poset.node_count().hash(&mut hasher);
        level.poset.edge_count().hash(&mut hasher);
        for value in level.section.values().values() {
            value.to_bits().hash(&mut hasher);
        }
    }

    hasher.finish()
}

/// Structural deduplication cache.
/// Stores structure only — MUST NOT store observables or metrics.
#[derive(Debug)]
pub struct CacheEntry {
    pub state: MultiScaleSystem,
}

#[derive(Debug, Default)]
pub struct CoordinatorState {
    pub proposal_cache: HashMap<u64, CacheEntry>,
}

impl CoordinatorState {
    pub fn new() -> Self {
        Self {
            proposal_cache: HashMap::new(),
        }
    }
}

// ═══════════════════════════════════════════════════════════════════
// Coordinator
// ═══════════════════════════════════════════════════════════════════

/// Thread-pool MPMC dispatcher for parallel candidate proposal.
///
/// Spawns N proposal worker threads, dispatches `(state, action)` tasks
/// via channel and collects proposal results. It does not evaluate or prune.
pub struct DistributedProposalCoordinator {
    tx_tasks: Sender<DistributedTask>,
    rx_results: Receiver<DistributedResult>,
    pub state: CoordinatorState,
    #[allow(dead_code)]
    worker_handles: Vec<thread::JoinHandle<()>>,
    task_counter: usize,
}

impl DistributedProposalCoordinator {
    /// Bootstrap the distributed environment: thread pool via synchronous queues.
    pub fn new(worker_count: usize) -> Self {
        let (tx_tasks, rx_worker_buffer) = channel();
        let (tx_worker_returns, rx_results) = channel();

        // MPMC: shared Receiver behind Arc<Mutex> — any idle worker pops the queue
        let shared_rx = Arc::new(Mutex::new(rx_worker_buffer));
        let mut handles = Vec::new();

        (0..worker_count).for_each(|_| {
            let rx = Arc::clone(&shared_rx);
            let tx = tx_worker_returns.clone();
            let handle = thread::spawn(move || {
                StatelessProposalWorker::worker_loop(rx, tx);
            });
            handles.push(handle);
        });

        Self {
            tx_tasks,
            rx_results,
            state: CoordinatorState::new(),
            worker_handles: handles,
            task_counter: 0,
        }
    }

    /// Dispatches multiple candidate actions and returns all proposal results.
    ///
    /// This function collects raw proposals only. It does NOT filter, rank,
    /// or prune. The name `dispatch_collect` reflects this contract.
    pub fn dispatch_collect(
        &mut self,
        base_state: &MultiScaleSystem,
        actions: Vec<DistributedAction>,
    ) -> Vec<DistributedResult> {
        let mut dispatched_count = 0;

        actions.into_iter().for_each(|action| {
            self.task_counter += 1;
            let task_id = format!("job_{}", self.task_counter);

            let task = DistributedTask {
                task_id,
                base_state: base_state.clone(),
                action,
            };

            if self.tx_tasks.send(task).is_ok() {
                dispatched_count += 1;
            }
        });

        let mut proposal_results = Vec::new();

        for _ in 0..dispatched_count {
            if let Ok(result) = self.rx_results.recv() {
                let new_hash = hash_state(&result.evolved_state);
                self.state
                    .proposal_cache
                    .entry(new_hash)
                    .or_insert(CacheEntry {
                        state: result.evolved_state.clone(),
                    });
                proposal_results.push(result);
            }
        }

        proposal_results
    }

    /// Backward-compatible shim. Prefer `dispatch_collect`.
    #[deprecated(note = "Use dispatch_collect; dead parameters removed.")]
    pub fn dispatch_filter_collect(
        &mut self,
        base_state: &MultiScaleSystem,
        actions: Vec<DistributedAction>,
        _causal_light_cone: &crate::obstruction_engine::observables::causal_light_cone::CausalLightCone,
        _steps_elapsed: u32,
        _eps: f64,
    ) -> Vec<DistributedResult> {
        self.dispatch_collect(base_state, actions)
    }
}
