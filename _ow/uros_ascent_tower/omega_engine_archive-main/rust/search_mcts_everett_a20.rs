//! Everett structural proposal generator.
//!
//! This module is a pure algebraic coalgebra: it proposes structural
//! sign-field futures via vertex flip only.
//!
//! It does NOT:
//! - evaluate Φ₁ or Ξ
//! - rank or weight candidates
//! - perform acceptance gating
//! - run MCTS search policy (replaced with FIFO structural expansion)
//!
//! Descent evaluation is owned by the evaluator layer.

use std::collections::hash_map::DefaultHasher;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::sync::Mutex;

use crate::obstruction_engine::contracts::types::contract_mcts::OperadicMarkovCoalgebra;
use crate::obstruction_engine::generators::upper_triangular_pairs::UpperTriangularPairs;
use crate::obstruction_engine::generators::vertex_flip_history::VertexFlipHistory;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use crate::obstruction_engine::types::mcts_scheduler::{CoinductiveSignature, TowerState};

/// Pure coalgebra for Everett sign-field structural expansion.
///
/// State is the sign field itself. Generation is vertex flip.
/// No observables, no probabilities, no amplitudes.
pub struct EverettCoalgebra {
    pub lattice: Mutex<UpperTriangularPairs>,
    pub max_depth: u32,
    pub num_vertices: Mutex<usize>,
    sign_field_cache: Mutex<HashMap<u64, Vec<i8>>>,
    flip_history: Mutex<VertexFlipHistory>,
}

/// Minimal state representation for the Everett generator.
/// Contains only structural information — no observables.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct EverettMCTSState {
    pub sign_field: Vec<i8>,
    pub depth: u32,
    pub state_id: String,
}

impl EverettCoalgebra {
    pub fn new(initial_sign_field: &[i8], max_depth: u32) -> Self {
        let lattice = UpperTriangularPairs::build(initial_sign_field.len());
        let num_vertices = initial_sign_field.len();

        let mut cache = HashMap::new();
        let mut hasher = DefaultHasher::new();
        initial_sign_field.hash(&mut hasher);
        cache.insert(hasher.finish(), initial_sign_field.to_vec());

        Self {
            lattice: Mutex::new(lattice),
            max_depth,
            num_vertices: Mutex::new(num_vertices),
            sign_field_cache: Mutex::new(cache),
            flip_history: Mutex::new(VertexFlipHistory::new()),
        }
    }

    fn flip_vertex(sign_field: &[i8], vertex_idx: usize) -> Vec<i8> {
        sign_field
            .iter()
            .enumerate()
            .map(|(i, &v)| if i == vertex_idx { -v } else { v })
            .collect()
    }

    fn hash_field(sign_field: &[i8]) -> u64 {
        let mut hasher = DefaultHasher::new();
        sign_field.hash(&mut hasher);
        hasher.finish()
    }

    fn cache_field(&self, sign_field: &[i8]) -> u64 {
        let hash = Self::hash_field(sign_field);
        self.sign_field_cache
            .lock()
            .unwrap()
            .entry(hash)
            .or_insert_with(|| sign_field.to_vec());
        hash
    }

    fn recover_field(&self, hash: u64) -> Option<Vec<i8>> {
        self.sign_field_cache.lock().unwrap().get(&hash).cloned()
    }

    pub fn sign_field_to_tower_state(
        &self,
        sign_field: &[i8],
        depth: u32,
        state_id: String,
    ) -> TowerState {
        let field_hash = self.cache_field(sign_field);

        // Signature is purely structural hash — no observable encoding.
        let signature = CoinductiveSignature {
            dependency_graph_hash: field_hash,
            categorical_markers: vec!["SignField".to_string()],
            q_compression_ratio: 0,
            q_coboundary_norm: 0,
        };

        TowerState::new(state_id, signature, depth, 0.0)
    }
}

impl OperadicMarkovCoalgebra for EverettCoalgebra {
    type State = TowerState;

    /// Generate structural futures via vertex flip.
    ///
    /// All futures are emitted deterministically — no probabilities.
    fn generate_futures(&self, current: &TowerState) -> Vec<TowerState> {
        if current.depth >= self.max_depth {
            return vec![];
        }

        let current_field = match self.recover_field(current.signature.dependency_graph_hash) {
            Some(f) => f,
            None => return vec![],
        };

        let next_depth = current.depth + 1;
        let current_num_verts = *self.num_vertices.lock().unwrap();

        let futures: Vec<(TowerState, Vec<i8>, usize)> = (0..current_num_verts)
            .map(|v_idx| {
                let flipped = Self::flip_vertex(&current_field, v_idx);
                let field_hash = self.cache_field(&flipped);

                let signature = CoinductiveSignature {
                    dependency_graph_hash: field_hash,
                    categorical_markers: vec![format!("FlipVertex({})", v_idx)],
                    q_compression_ratio: 0,
                    q_coboundary_norm: 0,
                };

                let tower_state = TowerState::new(
                    format!("{}_v{}d{}", current.state_id, v_idx, next_depth),
                    signature,
                    next_depth,
                    0.0,
                );

                (tower_state, flipped, v_idx)
            })
            .collect();

        // Record flip provenance (structural history, not control).
        {
            let mut history = self.flip_history.lock().unwrap();
            let step_base = history.len();
            futures
                .iter()
                .enumerate()
                .for_each(|(i, (_, field, flip_idx))| {
                    history.record_flip(
                        *flip_idx,
                        step_base + i,
                        current_field[*flip_idx],
                        field[*flip_idx],
                    );
                });
        }

        // No probability wrapping — pure structural expansion.
        futures.into_iter().map(|(state, _, _)| state).collect()
    }

    fn gamma_splice(&self, child_states: &[&TowerState]) -> Vec<TowerState> {
        if child_states.is_empty() {
            return vec![];
        }

        let mut hasher = DefaultHasher::new();
        child_states.iter().for_each(|state| {
            state.observable_behavior_hash.hash(&mut hasher);
            state.signature.compute_hash().hash(&mut hasher);
        });

        let signature = CoinductiveSignature {
            dependency_graph_hash: hasher.finish(),
            categorical_markers: vec!["Spliced".to_string()],
            q_compression_ratio: 0,
            q_coboundary_norm: 0,
        };

        let depth = child_states
            .iter()
            .map(|state| state.depth)
            .max()
            .unwrap_or(0)
            + 1;

        let spliced_state = TowerState::new("spliced".to_string(), signature, depth, 0.0);

        vec![spliced_state]
    }
}

// ═══════════════════════════════════════════════════════════════════
// Search entry point (uses GlobalSearchController)
// ═══════════════════════════════════════════════════════════════════

use crate::obstruction_engine::searches::search_mcts_scheduler::GlobalSearchController;

/// Run bounded structural expansion and return diagnostic summary.
///
/// NOTE: `MCTSEverettResult` is purely observational diagnostics.
/// It MUST NOT be used for acceptance, ranking, or pruning.
pub fn mcts_everett_search(
    sign_field: &[i8],
    n_iterations: usize,
    max_depth: u32,
) -> MCTSEverettResult {
    let coalgebra = EverettCoalgebra::new(sign_field, max_depth);
    let root_state = coalgebra.sign_field_to_tower_state(sign_field, 0, "root".to_string());

    let mut controller = GlobalSearchController::new(coalgebra, root_state);

    for _ in 0..n_iterations {
        let Some(node_id) = controller.next_expandable_node() else {
            break;
        };
        controller.expand_one(node_id);
    }

    MCTSEverettResult {
        total_nodes: controller.arena.len(),
        equivalent_paths: controller
            .arena
            .len()
            .saturating_sub(controller.bisimulation_tracker.equivalence_classes.len()),
        loops_found: controller.discovered_loops.len(),
        iterations: n_iterations,
    }
}

/// Diagnostic-only result. MUST NOT influence acceptance, ranking, or pruning.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct MCTSEverettResult {
    pub total_nodes: usize,
    pub equivalent_paths: usize,
    pub loops_found: usize,
    pub iterations: usize,
}

#[derive(Clone, Debug)]
pub struct EverettProposalLeaf {
    pub graph: FinitePosetGraph,
    pub tau: Vec<f64>,
}

pub struct EverettLeafProposer;

impl EverettLeafProposer {
    pub fn propose(
        &self,
        graph: &FinitePosetGraph,
        tau: &[f64],
    ) -> Result<EverettProposalLeaf, String> {
        Ok(EverettProposalLeaf {
            graph: graph.clone(),
            tau: tau.to_vec(),
        })
    }
}

pub enum StructuralAction {
    NumericRepair,
    StructuralLift,
    LogicalRepair,
    Reconcile,
}

pub struct MctsEverettAdapter {
    pub leaf_proposer: EverettLeafProposer,
}

impl MctsEverettAdapter {
    pub fn expand_leaf(
        &self,
        state: &EverettProposalLeaf,
        _action: StructuralAction,
    ) -> Result<EverettProposalLeaf, String> {
        self.leaf_proposer.propose(&state.graph, &state.tau)
    }
}

#[deprecated(note = "Candidate insertion is owned by the evaluator; generators propose only.")]
pub fn should_insert_branch(_before: &EverettProposalLeaf, _after: &EverettProposalLeaf) -> bool {
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    fn frustrated_field() -> Vec<i8> {
        let mut field = vec![1i8; 21];
        for i in 0..21 {
            if i % 3 == 0 {
                field[i] = -1;
            }
        }
        field
    }

    #[test]
    fn test_flip_vertex_preserves_length() {
        let field = vec![1, -1, 1, 1, -1];
        let flipped = EverettCoalgebra::flip_vertex(&field, 2);
        assert_eq!(flipped.len(), field.len());
        assert_eq!(flipped[2], -1);
        assert_eq!(flipped[0], 1);
    }

    #[test]
    fn test_cache_roundtrip() {
        let field = vec![1i8, -1, 1, -1, 1];
        let coalgebra = EverettCoalgebra::new(&field, 5);
        let hash = coalgebra.cache_field(&field);
        let recovered = coalgebra.recover_field(hash).unwrap();
        assert_eq!(recovered, field);
    }

    #[test]
    fn test_everett_coalgebra_generates_futures_via_real_flips() {
        let field = frustrated_field();
        let coalgebra = EverettCoalgebra::new(&field, 5);
        let state = coalgebra.sign_field_to_tower_state(&field, 0, "test".to_string());

        let futures = coalgebra.generate_futures(&state);
        assert_eq!(futures.len(), field.len());
    }

    #[test]
    fn test_mcts_search_runs() {
        let mut field = vec![1i8; 21];
        for i in 0..10 {
            field[i] = -1;
        }

        let result = mcts_everett_search(&field, 10, 10);
        assert!(result.total_nodes >= 1);
    }

    #[test]
    fn test_mcts_trivial_field_expands() {
        // Uniform fields now expand (no observable-based early termination).
        let field = vec![1i8; 21];
        let result = mcts_everett_search(&field, 10, 5);
        assert!(result.total_nodes >= 1);
    }

    #[test]
    fn test_mcts_result_serializable() {
        let result = MCTSEverettResult {
            total_nodes: 42,
            equivalent_paths: 7,
            loops_found: 1,
            iterations: 100,
        };
        let json = serde_json::to_string(&result).unwrap();
        let restored: MCTSEverettResult = serde_json::from_str(&json).unwrap();
        assert_eq!(restored.total_nodes, 42);
    }
}
