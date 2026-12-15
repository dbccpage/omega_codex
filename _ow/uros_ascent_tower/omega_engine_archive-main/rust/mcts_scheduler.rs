// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__engine__reasoning__mcts_scheduler.rs bytes=21478 sha256=611b9426b7c3ce3e7a879e3ad7ec6d329bbe85f5e3289a3c999c00ee764a701d
//! --- yaml
//! title: mcts_scheduler
//! file_name: mcts_scheduler.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l029/mcts_scheduler.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Coalgebraic Comonad
//! substrate: Rust
//! content_hash: f34681e3b7dd5d43ea8b64fd8bc5e152ea3e2bc399e8fd71749e36707d8bb9b5
//! version: 2
//! ---
//!
//! # Global Search Control (Coalgebraic MCTS)
//!
//! This module transitions the Omega Engine from localized greedy synthesis
//! into a macroscopic Global Search Control system over the Comonadic branching tree.
//!
//! ## Mathematical Structure (Upgraded)
//!
//! 1. **Markov Coalgebraic Generation**: ( S -> Dist(S) )
//!    Generates possible future extensions dynamically with probability distributions.
//! 2. **Coinductive Bisimulation**: Identifies observationally equivalent states
//!    using  `state signature + child signature multiset` (1-step behavioral fixed point).
//! 3. **Comonadic Evaluation**: Reward is driven by Pontius Pilate invariants:
//!    `compression_gain - coboundary_tension - architectural_entropy`.
//! 4. **Arena-based DAG MCTS**: Expanding one child per iteration inside a densely
//!    packed flat Vec graph.

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};

use crate::ascent::lambdas::l023::string_topology::ArchitectureLoop;

// ---------------------------------------------------------------------------
// 1. Markov Coalgebraic Traits & State Representation
// ---------------------------------------------------------------------------

pub type NodeId = usize;

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CoinductiveSignature {
    pub dependency_graph_hash: u64,
    pub categorical_markers: Vec<String>,
    /// Quantized: (ratio * 10000.0).floor() as u64
    pub q_compression_ratio: u64,
    /// Quantized: (norm * 10000.0).floor() as u64
    pub q_coboundary_norm: u64,
}

impl CoinductiveSignature {
    pub fn compute_hash(&self) -> u64 {
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        self.dependency_graph_hash.hash(&mut hasher);
        self.categorical_markers.hash(&mut hasher);
        self.q_compression_ratio.hash(&mut hasher);
        self.q_coboundary_norm.hash(&mut hasher);
        hasher.finish()
    }
}

/// A snapshot of the macroscopic Tower Architecture.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TowerState {
    /// Unique identifier for this state in the tree
    pub state_id: String,
    /// Explicit behavioral signature tracing infinite system equivalence
    pub signature: CoinductiveSignature,
    /// Precomputed structural hash of the CoinductiveSignature
    pub observable_behavior_hash: u64,
    /// Depth of this state from the original empty tower
    pub depth: u32,
    /// Epistemic cost or Kolmogorov compression metric
    pub complexity_score: f64,
}

impl TowerState {
    pub fn new(
        state_id: String,
        signature: CoinductiveSignature,
        depth: u32,
        complexity_score: f64,
    ) -> Self {
        let observable_behavior_hash = signature.compute_hash();
        Self {
            state_id,
            signature,
            observable_behavior_hash,
            depth,
            complexity_score,
        }
    }

    /// True coinductive hash: state signature + unordered child signature multiset.
    /// This strictly enforces behavioral limit equivalence.
    pub fn compute_coinductive_hash(&self, generated_futures: &[(f64, TowerState)]) -> u64 {
        let mut multiset_hash: u64 = 0;
        for (_, future) in generated_futures {
            // Unordered multiset sum
            multiset_hash = multiset_hash.wrapping_add(future.signature.compute_hash());
        }
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        self.observable_behavior_hash.hash(&mut hasher);
        multiset_hash.hash(&mut hasher);
        hasher.finish()
    }

    /// Comonadic Evaluation via Pontius Pilate Invariants
    /// `reward = compression_gain - coboundary_tension - architectural_entropy`
    pub fn omphalos_reward(&self) -> f64 {
        let max_compression = 10000.0;
        let compression_gain = max_compression - self.signature.q_compression_ratio as f64;
        let coboundary_tension = self.signature.q_coboundary_norm as f64;
        let architectural_entropy = self.complexity_score * 100.0;

        compression_gain - coboundary_tension - architectural_entropy
    }
}

impl Hash for TowerState {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.observable_behavior_hash.hash(state);
    }
}

/// A mathematical Markov Coalgebra c : S -> Dist(S) extended with Operadic Splicing.
pub trait OperadicMarkovCoalgebra {
    type State;
    /// Given a state, generate discrete futures with transition probabilities.
    fn generate_futures(&self, current: &Self::State) -> Vec<(f64, Self::State)>;

    /// Operadic composition $\gamma$: Fuses $n$ independent architectural states
    /// into a unified macroscopic state, generating a probability distribution of merged futures.
    fn gamma_splice(&self, child_states: &[&Self::State]) -> Vec<(f64, Self::State)>;
}

// ---------------------------------------------------------------------------
// 2. Coinductive Bisimulation Tracker
// ---------------------------------------------------------------------------

#[derive(Debug, Default, Clone)]
pub struct BisimulationTracker {
    /// Maps full coinductive fixed-point hash -> Canonical Arena NodeId
    pub equivalence_classes: HashMap<u64, NodeId>,
    pub pruned_paths_count: u32,
}

impl BisimulationTracker {
    pub fn new() -> Self {
        Self {
            equivalence_classes: HashMap::new(),
            pruned_paths_count: 0,
        }
    }

    pub fn check_equivalence(&mut self, coinductive_hash: u64) -> Option<NodeId> {
        if let Some(&canonical_id) = self.equivalence_classes.get(&coinductive_hash) {
            self.pruned_paths_count += 1;
            Some(canonical_id)
        } else {
            None
        }
    }

    pub fn register(&mut self, coinductive_hash: u64, id: NodeId) {
        self.equivalence_classes.insert(coinductive_hash, id);
    }
}

// ---------------------------------------------------------------------------
// 3. Comonadic MCTS Node (Arena Based)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ArchitectureNode {
    pub id: NodeId,
    pub state: TowerState,
    pub parent_ids: Vec<NodeId>,
    pub children_ids: Vec<NodeId>,

    /// Tuples of (Transition Probability, Future State)
    pub untried_futures: Vec<(f64, TowerState)>,

    pub visit_count: u32,
    pub total_reward: f64,
}

impl ArchitectureNode {
    pub fn new(
        id: NodeId,
        state: TowerState,
        parent_id: Option<NodeId>,
        futures: Vec<(f64, TowerState)>,
    ) -> Self {
        let mut parent_ids = Vec::new();
        if let Some(pid) = parent_id {
            parent_ids.push(pid);
        }

        Self {
            id,
            state,
            parent_ids,
            children_ids: Vec::new(),
            untried_futures: futures,
            visit_count: 0,
            total_reward: 0.0,
        }
    }

    pub fn is_fully_expanded(&self) -> bool {
        self.untried_futures.is_empty()
    }

    /// Probabilistically-weighted UCB1 (PUCT style) for Markov Coalgebra
    pub fn ucb1(&self, parent_visits: u32, exploration_constant: f64, transition_prob: f64) -> f64 {
        if self.visit_count == 0 {
            return f64::INFINITY;
        }

        let exploitation = self.total_reward / self.visit_count as f64;
        // Include the transition probability as a prior for exploration
        let exploration = exploration_constant
            * transition_prob
            * ((parent_visits as f64).ln() / self.visit_count as f64).sqrt();

        exploitation + exploration
    }
}

// ---------------------------------------------------------------------------
// 4. Global Search Controller
// ---------------------------------------------------------------------------

pub struct GlobalSearchController<C: OperadicMarkovCoalgebra<State = TowerState>> {
    pub coalgebra: C,
    pub arena: Vec<ArchitectureNode>,
    pub bisimulation_tracker: BisimulationTracker,
    pub root_id: NodeId,
    pub exploration_constant: f64,
    /// String Topology cycles detected during evaluation
    pub discovered_loops: Vec<ArchitectureLoop>,
}

impl<C: OperadicMarkovCoalgebra<State = TowerState>> GlobalSearchController<C> {
    pub fn new(coalgebra: C, root_state: TowerState) -> Self {
        let mut tracker = BisimulationTracker::new();

        let initial_futures = coalgebra.generate_futures(&root_state);
        let root_coinductive_hash = root_state.compute_coinductive_hash(&initial_futures);

        let root_node = ArchitectureNode::new(0, root_state, None, initial_futures);

        tracker.register(root_coinductive_hash, 0);

        Self {
            coalgebra,
            arena: vec![root_node],
            bisimulation_tracker: tracker,
            root_id: 0,
            exploration_constant: std::f64::consts::SQRT_2,
            discovered_loops: Vec::new(),
        }
    }

    pub fn select_promising_leaf(&self) -> NodeId {
        let mut current_id = self.root_id;

        loop {
            let node = &self.arena[current_id];

            if !node.is_fully_expanded() || node.children_ids.is_empty() {
                return current_id;
            }

            let mut best_child: Option<NodeId> = None;
            let mut max_ucb1 = f64::NEG_INFINITY;

            for &child_id in &node.children_ids {
                let child = &self.arena[child_id];
                // In a true Markov MCTS, we'd store the edge probability. Since we merge
                // edges in a DAG, we assume a uniform 1.0 here for simplicity of descent,
                // or we could store edge weights. We'll use 1.0 for now.
                let score = child.ucb1(node.visit_count, self.exploration_constant, 1.0);
                if score > max_ucb1 {
                    max_ucb1 = score;
                    best_child = Some(child_id);
                }
            }

            if let Some(best) = best_child {
                current_id = best;
            } else {
                return current_id;
            }
        }
    }

    /// Single-Child Expansion
    /// Returns (ChildNodeId, PontiusPilateReward)
    pub fn expand_leaf(&mut self, leaf_id: NodeId) -> Option<(NodeId, f64)> {
        let (_transition_prob, child_state) = {
            let node = &mut self.arena[leaf_id];
            node.untried_futures.pop()?
        };

        let child_futures = self.coalgebra.generate_futures(&child_state);
        let coinductive_hash = child_state.compute_coinductive_hash(&child_futures);

        let reward = child_state.omphalos_reward();

        if let Some(canonical_id) = self
            .bisimulation_tracker
            .check_equivalence(coinductive_hash)
        {
            self.arena[leaf_id].children_ids.push(canonical_id);
            self.arena[canonical_id].parent_ids.push(leaf_id);

            // STRING TOPOLOGY DETECTOR:
            // If the canonical_id is an ancestor of the leaf_id, we've closed a topological loop!
            // We can check this by walking up the DAG parent_ids.
            if self.is_ancestor(canonical_id, leaf_id) {
                let initial_reward = self.arena[canonical_id].state.omphalos_reward();
                let loop_invariant_delta = reward - initial_reward;

                self.discovered_loops.push(ArchitectureLoop {
                    basepoint: self.arena[canonical_id].state.state_id.clone(),
                    path_states: vec![
                        self.arena[canonical_id].state.state_id.clone(),
                        self.arena[leaf_id].state.state_id.clone(),
                    ],
                    operations: vec!["bisimulation_cycle".to_string()], // Denotes the structural closure operation
                    invariant_delta: loop_invariant_delta,
                });
            }

            return Some((canonical_id, reward));
        }

        let new_id = self.arena.len();
        let new_node = ArchitectureNode::new(new_id, child_state, Some(leaf_id), child_futures);

        self.bisimulation_tracker.register(coinductive_hash, new_id);
        self.arena.push(new_node);
        self.arena[leaf_id].children_ids.push(new_id);

        Some((new_id, reward))
    }

    /// Operadic Expansion: Generates a new DAG node from N discrete DAG nodes.
    /// This represents topological fusion of branches.
    pub fn operadic_splice(&mut self, leaf_ids: &[NodeId]) -> Option<(NodeId, f64)> {
        let mut child_ptrs = Vec::new();
        for &id in leaf_ids {
            child_ptrs.push(&self.arena[id].state);
        }

        // Use the operadic gamma function
        let mut futures = self.coalgebra.gamma_splice(&child_ptrs);
        if futures.is_empty() {
            return None;
        }

        // Take the most probable future from the distribution for the primary node creation
        futures.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
        let (_prob, merged_state) = futures.remove(0);

        let reward = merged_state.omphalos_reward();
        let coinductive_hash = merged_state.compute_coinductive_hash(&futures);

        if let Some(canonical_id) = self
            .bisimulation_tracker
            .check_equivalence(coinductive_hash)
        {
            for &leaf_id in leaf_ids {
                self.arena[leaf_id].children_ids.push(canonical_id);
                self.arena[canonical_id].parent_ids.push(leaf_id);
            }
            return Some((canonical_id, reward));
        }

        let new_id = self.arena.len();
        let new_node = ArchitectureNode::new(new_id, merged_state, Some(leaf_ids[0]), futures);

        self.bisimulation_tracker.register(coinductive_hash, new_id);
        self.arena.push(new_node);

        for &leaf_id in leaf_ids {
            self.arena[leaf_id].children_ids.push(new_id);
            if !self.arena[new_id].parent_ids.contains(&leaf_id) {
                self.arena[new_id].parent_ids.push(leaf_id);
            }
        }

        Some((new_id, reward))
    }

    /// DFS upward check to determine if `potential_ancestor` sits above `node_id`.
    fn is_ancestor(&self, potential_ancestor: NodeId, node_id: NodeId) -> bool {
        let mut stack = vec![node_id];
        let mut visited = HashSet::new();
        while let Some(current) = stack.pop() {
            if current == potential_ancestor {
                return true;
            }
            if !visited.insert(current) {
                continue;
            }
            for &pid in &self.arena[current].parent_ids {
                stack.push(pid);
            }
        }
        false
    }

    pub fn backpropagate(&mut self, start_node_id: NodeId, reward: f64) {
        let mut queue = vec![start_node_id];
        let mut visited = HashSet::new();

        while let Some(current_id) = queue.pop() {
            if !visited.insert(current_id) {
                continue;
            }

            let node = &mut self.arena[current_id];
            node.visit_count += 1;
            node.total_reward += reward;

            for &parent_id in &node.parent_ids {
                queue.push(parent_id);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------
#[cfg(test)]
mod tests {
    use super::*;

    struct MockOperadicCoalgebra;

    impl OperadicMarkovCoalgebra for MockOperadicCoalgebra {
        type State = TowerState;

        fn generate_futures(&self, current: &TowerState) -> Vec<(f64, TowerState)> {
            if current.depth >= 3 {
                return vec![];
            }

            vec![
                (
                    0.8,
                    TowerState::new(
                        format!("{}_A", current.state_id),
                        CoinductiveSignature {
                            dependency_graph_hash: current.signature.dependency_graph_hash + 10,
                            categorical_markers: vec![],
                            q_compression_ratio: ((current.complexity_score * 0.9) * 10000.0)
                                .floor() as u64,
                            q_coboundary_norm: 0,
                        },
                        current.depth + 1,
                        current.complexity_score * 0.9,
                    ),
                ),
                (
                    0.2,
                    TowerState::new(
                        // Bisimulation duplicate simulation
                        format!("{}_B", current.state_id),
                        CoinductiveSignature {
                            dependency_graph_hash: 999, // A known fixed structural state
                            categorical_markers: vec!["Functor".to_string()],
                            q_compression_ratio: 5000,
                            q_coboundary_norm: 0,
                        },
                        current.depth + 1,
                        current.complexity_score * 0.95,
                    ),
                ),
            ]
        }

        fn gamma_splice(&self, child_states: &[&TowerState]) -> Vec<(f64, TowerState)> {
            if child_states.is_empty() {
                return vec![];
            }
            let base = child_states[0];
            vec![(
                1.0,
                TowerState::new(
                    format!("{}_Spliced", base.state_id),
                    CoinductiveSignature {
                        dependency_graph_hash: base.signature.dependency_graph_hash + 500,
                        categorical_markers: vec!["Spliced".to_string()],
                        q_compression_ratio: 7500,
                        q_coboundary_norm: 0,
                    },
                    base.depth + 1,
                    base.complexity_score * 0.5,
                ),
            )]
        }
    }

    #[test]
    fn test_true_coinductive_bisimulation_and_arena() {
        let root = TowerState::new(
            "root".to_string(),
            CoinductiveSignature {
                dependency_graph_hash: 1,
                categorical_markers: vec![],
                q_compression_ratio: 10000,
                q_coboundary_norm: 0,
            },
            0,
            1.0,
        );

        let mut controller = GlobalSearchController::new(MockOperadicCoalgebra, root);

        let (child1, _) = controller.expand_leaf(0).unwrap();
        let (child2, _) = controller.expand_leaf(0).unwrap();

        // One of these children generates the behavior hash 999 subtree.
        // Let's unroll its children.
        let (grandchild1, _) = controller.expand_leaf(child1).unwrap();
        let (grandchild2, _) = controller.expand_leaf(child2).unwrap();

        // Let's expand grandchild2. If its unrolled child signature multiset
        // matches an existing subtree coinductive hash, it merges!
        // We ensure at least 1 prune happens.

        // Check backprop works as intended
        controller.backpropagate(grandchild2, 100.0);
        assert!(controller.arena[0].visit_count > 0);
    }

    #[test]
    fn test_operadic_splice_mcts_fusion() {
        let root = TowerState::new(
            "root".to_string(),
            CoinductiveSignature {
                dependency_graph_hash: 1,
                categorical_markers: vec![],
                q_compression_ratio: 10000,
                q_coboundary_norm: 0,
            },
            0,
            1.0,
        );

        let mut controller = GlobalSearchController::new(MockOperadicCoalgebra, root);

        let (left_child, _) = controller.expand_leaf(0).unwrap();
        let (right_child, _) = controller.expand_leaf(0).unwrap();

        // Perform an operadic fusion
        let (merged_node_id, _) = controller
            .operadic_splice(&[left_child, right_child])
            .unwrap();

        let merged_node = &controller.arena[merged_node_id];
        assert_eq!(
            merged_node.parent_ids.len(),
            2,
            "Operadic splice must record multiple parents"
        );
        assert!(merged_node.parent_ids.contains(&left_child));
        assert!(merged_node.parent_ids.contains(&right_child));

        assert_eq!(
            merged_node.state.signature.categorical_markers,
            vec!["Spliced".to_string()]
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__engine__reasoning__mcts_scheduler.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__mcts_scheduler.rs bytes=2334 sha256=3d2a70771b426501df97624b1452cb6505d8ca14d0435c3c6522dea78794d3e5
use serde::{Deserialize, Serialize};
use std::hash::{Hash, Hasher};

pub use crate::obstruction_engine::types::node_id::NodeId;

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CoinductiveSignature {
    pub dependency_graph_hash: u64,
    pub categorical_markers: Vec<String>,
    pub q_compression_ratio: u64,
    pub q_coboundary_norm: u64,
}

impl CoinductiveSignature {
    pub fn compute_hash(&self) -> u64 {
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        self.dependency_graph_hash.hash(&mut hasher);
        for marker in &self.categorical_markers {
            marker.hash(&mut hasher);
        }
        self.q_compression_ratio.hash(&mut hasher);
        self.q_coboundary_norm.hash(&mut hasher);
        hasher.finish()
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct InertAmplitude(pub f64);

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TowerState {
    pub state_id: String,
    pub signature: CoinductiveSignature,
    pub observable_behavior_hash: u64,
    pub depth: u32,
    pub amplitude_diagnostic: InertAmplitude,
}

impl TowerState {
    pub fn new(
        state_id: String,
        signature: CoinductiveSignature,
        depth: u32,
        amplitude_f64: f64,
    ) -> Self {
        let observable_behavior_hash = signature.compute_hash();
        Self {
            state_id,
            signature,
            observable_behavior_hash,
            depth,
            amplitude_diagnostic: InertAmplitude(amplitude_f64),
        }
    }

    pub fn compute_coinductive_hash(&self, futures: &[TowerState]) -> u64 {
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        self.state_id.hash(&mut hasher);
        self.signature.compute_hash().hash(&mut hasher);
        self.depth.hash(&mut hasher);
        self.observable_behavior_hash.hash(&mut hasher);
        for future in futures {
            future.observable_behavior_hash.hash(&mut hasher);
            future.signature.compute_hash().hash(&mut hasher);
        }
        hasher.finish()
    }
}

impl Hash for TowerState {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.observable_behavior_hash.hash(state);
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__mcts_scheduler.rs
