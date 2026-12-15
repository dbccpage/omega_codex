// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__engine__reasoning__mcts.rs bytes=23295 sha256=1deb7ae20887d1ecae165526aab739b69670ea175b5d7125a448b4c4852b8cb8
//! --- yaml
//! title: mcts
//! file_name: mcts.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l029/mcts.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! lambda: L029
//! tower_address: ascent.lambdas.l029.mcts
//! content_hash: 9689367c12dff0b49aba9e049cadd7d230d5343d11c82655f11d62cdee1b720f
//! version: 1
//! ---
//! # Monte Carlo Tree Search for Mutation Space Navigation
//!
//! Replaces the rule-based evolution strategy selection in `PromptForge` with
//! an MCTS-guided search through the space of possible morphism mutations.
//!
//! The mutation space is a tree where:
//! - Each **node** is an `(EvolutionStrategy, Vec<AntiMorphismConstraint>)` pair
//! - Each **edge** is a specific constraint mutation applied to the parent
//! - **Reward** is the epistemic value from the resulting morphism execution
//!
//! MCTS uses UCB1 to balance exploration of untried strategies against
//! exploitation of strategies that historically produce high epistemic value.
//!
//! Key invariant: the tree is scoped per-domain (PhysicsDomain). A strategy
//! that works for QFT may be useless for CondensedMatter.

use serde::{Deserialize, Serialize};
use std::collections::HashMap;

use crate::omega_engine::omega_engine_forge::EvolutionStrategy;
use crate::omega_engine::omega_engine_physics::PhysicsDomain;
use crate::omega_engine::omega_engine_trace::AntiMorphismConstraint;

// ---------------------------------------------------------------------------
// 1. MCTSNode — a single node in the mutation search tree
// ---------------------------------------------------------------------------

/// A node in the MCTS mutation tree.
///
/// Each node represents a specific evolution action:
/// `(strategy, constraints)` that was applied to a morphism.
/// Children represent further refinements of that strategy.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MCTSNode {
    /// Unique node identifier
    pub id: String,
    /// The evolution strategy this node represents
    pub strategy: EvolutionStrategy,
    /// Constraints applied at this node (deterministic, not LLM-generated)
    pub constraints: Vec<AntiMorphismConstraint>,
    /// Parent node ID (None for root)
    pub parent_id: Option<String>,
    /// Child node IDs
    pub children: Vec<String>,

    // --- UCB1 statistics ---
    /// Total reward accumulated through this node (sum of epistemic values)
    pub total_reward: f64,
    /// Number of times this node has been visited (simulations through it)
    pub visit_count: u32,
    /// Number of times this node produced a sign-problem detection
    /// (separate counter to weight FSP-relevant paths)
    pub sign_detections: u32,
    /// Whether this node has been fully expanded (all children created)
    pub fully_expanded: bool,
}

impl MCTSNode {
    /// Create a new root node with a given strategy.
    pub fn root(id: &str, strategy: EvolutionStrategy) -> Self {
        Self {
            id: id.to_string(),
            strategy,
            constraints: Vec::new(),
            parent_id: None,
            children: Vec::new(),
            total_reward: 0.0,
            visit_count: 0,
            sign_detections: 0,
            fully_expanded: false,
        }
    }

    /// Create a child node.
    pub fn child(
        id: &str,
        parent_id: &str,
        strategy: EvolutionStrategy,
        constraints: Vec<AntiMorphismConstraint>,
    ) -> Self {
        Self {
            id: id.to_string(),
            strategy,
            constraints,
            parent_id: Some(parent_id.to_string()),
            children: Vec::new(),
            total_reward: 0.0,
            visit_count: 0,
            sign_detections: 0,
            fully_expanded: false,
        }
    }

    /// UCB1 score for this node.
    ///
    /// UCB1 = (Q/N) + C * sqrt(ln(N_parent) / N)
    ///
    /// Where:
    /// - Q = total_reward (epistemic value sum)
    /// - N = visit_count
    /// - N_parent = parent's visit count
    /// - C = exploration constant (sqrt(2) by default, boosted for FSP)
    ///
    /// FSP bonus: nodes that detect sign problems get a bonus term
    /// proportional to their sign detection rate. This biases the search
    /// toward strategies that surface genuine topological obstructions
    /// rather than strategies that produce "nice" but shallow results.
    pub fn ucb1(&self, parent_visits: u32, exploration_constant: f64) -> f64 {
        if self.visit_count == 0 {
            return f64::INFINITY; // Unvisited nodes have infinite priority
        }

        let exploitation = self.total_reward / self.visit_count as f64;
        let exploration =
            exploration_constant * ((parent_visits as f64).ln() / self.visit_count as f64).sqrt();

        // FSP bonus: sign detection rate * 0.5
        let sign_bonus = if self.visit_count > 0 {
            0.5 * (self.sign_detections as f64 / self.visit_count as f64)
        } else {
            0.0
        };

        exploitation + exploration + sign_bonus
    }

    /// Mean reward (exploitation term only).
    pub fn mean_reward(&self) -> f64 {
        if self.visit_count == 0 {
            0.0
        } else {
            self.total_reward / self.visit_count as f64
        }
    }
}

// ---------------------------------------------------------------------------
// 2. MCTSTree — the complete search tree scoped by domain
// ---------------------------------------------------------------------------

/// The MCTS mutation search tree.
///
/// Scoped per `PhysicsDomain`: each domain maintains its own tree
/// because effective mutation strategies differ between QFT, CondMat, etc.
///
/// The tree persists across morphism generations within a forge session,
/// accumulating knowledge about which strategies produce epistemic value.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MCTSTree {
    /// Domain this tree covers
    pub domain: PhysicsDomain,
    /// All nodes indexed by ID
    pub nodes: HashMap<String, MCTSNode>,
    /// Root node IDs (one per base strategy)
    pub roots: Vec<String>,
    /// Exploration constant (default: sqrt(2))
    pub exploration_constant: f64,
    /// Counter for generating unique node IDs
    next_id: u32,
}

impl MCTSTree {
    /// Create a new MCTS tree for a given domain.
    ///
    /// Initializes root nodes for each base `EvolutionStrategy`.
    pub fn new(domain: PhysicsDomain) -> Self {
        let mut tree = Self {
            domain,
            nodes: HashMap::new(),
            roots: Vec::new(),
            exploration_constant: std::f64::consts::SQRT_2,
            next_id: 0,
        };

        // Create root nodes for each base strategy
        let strategies = [
            EvolutionStrategy::Standard,
            EvolutionStrategy::ConstraintInjection,
            EvolutionStrategy::OrthonormalRotation,
            EvolutionStrategy::Refinement,
        ];

        for strategy in strategies {
            let id = tree.mint_id();
            let node = MCTSNode::root(&id, strategy);
            tree.roots.push(id.clone());
            tree.nodes.insert(id, node);
        }

        tree
    }

    /// Generate a unique node ID.
    fn mint_id(&mut self) -> String {
        let id = format!("mcts-{}", self.next_id);
        self.next_id += 1;
        id
    }

    /// **SELECT**: Choose the most promising leaf node via UCB1 tree policy.
    ///
    /// Starting from the virtual root (comparing all root nodes), descend
    /// the tree by always choosing the child with the highest UCB1 score.
    /// Stop when we reach a node that is not fully expanded or is a leaf.
    pub fn select(&self) -> Option<&MCTSNode> {
        if self.roots.is_empty() {
            return None;
        }

        // Select best root by UCB1 (use total tree visits as "parent visits")
        let total_visits: u32 = self
            .roots
            .iter()
            .filter_map(|id| self.nodes.get(id))
            .map(|n| n.visit_count)
            .sum();

        // If total_visits is 0, pick first unvisited root
        let parent_visits = total_visits.max(1);

        let mut current = self
            .roots
            .iter()
            .filter_map(|id| self.nodes.get(id))
            .max_by(|a, b| {
                a.ucb1(parent_visits, self.exploration_constant)
                    .partial_cmp(&b.ucb1(parent_visits, self.exploration_constant))
                    .unwrap_or(std::cmp::Ordering::Equal)
            })?;

        // Descend the tree following UCB1 with Progressive Widening
        loop {
            // Progressive Widening: limit children consideration to k * N^alpha
            let k = 2.0;
            let alpha = 0.5;
            let max_children = (k * (current.visit_count as f64).powf(alpha)).ceil() as usize;
            let allowed_children = max_children.max(1);

            if current.children.len() < allowed_children
                || (!current.fully_expanded && current.children.is_empty())
            {
                return Some(current);
            }

            let next = current
                .children
                .iter()
                .filter_map(|id| self.nodes.get(id))
                .max_by(|a, b| {
                    a.ucb1(current.visit_count, self.exploration_constant)
                        .partial_cmp(&b.ucb1(current.visit_count, self.exploration_constant))
                        .unwrap_or(std::cmp::Ordering::Equal)
                });

            match next {
                Some(n) => current = n,
                None => return Some(current),
            }
        }
    }

    /// **EXPAND**: Create a child node from a parent with a new constraint.
    ///
    /// Returns the new child's ID.
    pub fn expand(
        &mut self,
        parent_id: &str,
        strategy: EvolutionStrategy,
        constraints: Vec<AntiMorphismConstraint>,
    ) -> Option<String> {
        let child_id = self.mint_id();
        let child = MCTSNode::child(&child_id, parent_id, strategy, constraints);
        self.nodes.insert(child_id.clone(), child);

        if let Some(parent) = self.nodes.get_mut(parent_id) {
            parent.children.push(child_id.clone());
        }

        Some(child_id)
    }

    /// **BACKPROPAGATE**: Update statistics from a leaf back to the root.
    ///
    /// After a simulation (morphism execution), propagate the reward
    /// (epistemic value) back up the tree.
    pub fn backpropagate(&mut self, node_id: &str, reward: f64, sign_detected: bool) {
        let mut current_id = Some(node_id.to_string());

        while let Some(id) = current_id {
            if let Some(node) = self.nodes.get_mut(&id) {
                node.visit_count += 1;
                node.total_reward += reward;
                if sign_detected {
                    node.sign_detections += 1;
                }
                current_id = node.parent_id.clone();
            } else {
                break;
            }
        }
    }

    /// Mark a node as fully expanded (all possible children have been created).
    pub fn mark_expanded(&mut self, node_id: &str) {
        if let Some(node) = self.nodes.get_mut(node_id) {
            node.fully_expanded = true;
        }
    }

    /// Get the best strategy from accumulated experience.
    ///
    /// Unlike `select()` (which uses UCB1 for exploration), this uses
    /// pure exploitation: the root with the highest mean reward.
    /// Used when the forge needs a "final answer" strategy.
    pub fn best_strategy(&self) -> Option<(&EvolutionStrategy, Vec<AntiMorphismConstraint>)> {
        self.roots
            .iter()
            .filter_map(|id| self.nodes.get(id))
            .filter(|n| n.visit_count > 0)
            .max_by(|a, b| {
                a.mean_reward()
                    .partial_cmp(&b.mean_reward())
                    .unwrap_or(std::cmp::Ordering::Equal)
            })
            .map(|n| (&n.strategy, n.constraints.clone()))
    }

    /// Get strategy recommendation from MCTS selection.
    ///
    /// Returns `(strategy, constraints, node_id)` for the forge to use.
    /// The `node_id` should be passed back to `backpropagate()` after
    /// the morphism execution produces a result.
    pub fn recommend(&self) -> Option<(EvolutionStrategy, Vec<AntiMorphismConstraint>, String)> {
        let node = self.select()?;
        Some((
            node.strategy.clone(),
            node.constraints.clone(),
            node.id.clone(),
        ))
    }

    /// Total simulations across all roots.
    pub fn total_simulations(&self) -> u32 {
        self.roots
            .iter()
            .filter_map(|id| self.nodes.get(id))
            .map(|n| n.visit_count)
            .sum()
    }

    /// Number of nodes in the tree.
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }
}

// ---------------------------------------------------------------------------
// 3. MCTSForgeIntegration — bridge between MCTS and PromptForge
// ---------------------------------------------------------------------------

/// Per-domain MCTS trees managed by the forge.
///
/// The forge holds one `MCTSTree` per active `PhysicsDomain`.
/// When `observe_outcome` triggers an `Evolve` action, the forge
/// consults the MCTS tree for the relevant domain instead of using
/// the hardcoded rule-based strategy selection.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct MCTSForgeState {
    /// One MCTS tree per active domain
    pub trees: HashMap<String, MCTSTree>,
    /// Pending node IDs awaiting backpropagation (morphism_id -> mcts_node_id)
    pub pending_simulations: HashMap<String, String>,
}

impl MCTSForgeState {
    pub fn new() -> Self {
        Self {
            trees: HashMap::new(),
            pending_simulations: HashMap::new(),
        }
    }

    /// Get or create the MCTS tree for a domain.
    pub fn tree_for(&mut self, domain: &PhysicsDomain) -> &mut MCTSTree {
        let key = format!("{:?}", domain);
        self.trees
            .entry(key)
            .or_insert_with(|| MCTSTree::new(domain.clone()))
    }

    /// Select strategy via MCTS for a given domain.
    ///
    /// Returns `(strategy, constraints)` and records the pending simulation
    /// so the result can be backpropagated when the outcome arrives.
    pub fn select_strategy(
        &mut self,
        domain: &PhysicsDomain,
        morphism_id: &str,
    ) -> Option<(EvolutionStrategy, Vec<AntiMorphismConstraint>)> {
        let tree = self.tree_for(domain);
        let (strategy, constraints, node_id) = tree.recommend()?;
        self.pending_simulations
            .insert(morphism_id.to_string(), node_id);
        Some((strategy, constraints))
    }

    /// Backpropagate outcome reward for a completed morphism execution.
    pub fn record_outcome(
        &mut self,
        domain: &PhysicsDomain,
        morphism_id: &str,
        reward: f64,
        sign_detected: bool,
    ) {
        if let Some(node_id) = self.pending_simulations.remove(morphism_id) {
            let key = format!("{:?}", domain);
            if let Some(tree) = self.trees.get_mut(&key) {
                tree.backpropagate(&node_id, reward, sign_detected);
            }
        }
    }

    /// Expand a node in the domain tree with a new constraint-strategy pair.
    pub fn expand(
        &mut self,
        domain: &PhysicsDomain,
        parent_node_id: &str,
        strategy: EvolutionStrategy,
        constraints: Vec<AntiMorphismConstraint>,
    ) -> Option<String> {
        let key = format!("{:?}", domain);
        self.trees
            .get_mut(&key)?
            .expand(parent_node_id, strategy, constraints)
    }
}

// ---------------------------------------------------------------------------
// 4. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::omega_engine::omega_engine_physics::{PhysicsDomain, QFTSubfield};

    fn qft_domain() -> PhysicsDomain {
        PhysicsDomain::QuantumFieldTheory {
            subfield: QFTSubfield::Perturbative,
        }
    }

    #[test]
    fn test_tree_initialization() {
        let tree = MCTSTree::new(qft_domain());
        assert_eq!(tree.roots.len(), 4); // Standard, ConstraintInjection, OrthonormalRotation, Refinement
        assert_eq!(tree.node_count(), 4);
        assert_eq!(tree.total_simulations(), 0);
    }

    #[test]
    fn test_ucb1_unvisited_is_infinite() {
        let node = MCTSNode::root("test", EvolutionStrategy::Standard);
        assert_eq!(node.ucb1(10, std::f64::consts::SQRT_2), f64::INFINITY);
    }

    #[test]
    fn test_ucb1_visited_node() {
        let mut node = MCTSNode::root("test", EvolutionStrategy::Standard);
        node.visit_count = 10;
        node.total_reward = 5.0;

        let score = node.ucb1(100, std::f64::consts::SQRT_2);
        // exploitation = 5/10 = 0.5
        // exploration = sqrt(2) * sqrt(ln(100)/10) ~= 1.414 * sqrt(0.4605) ~= 0.96
        assert!(score > 0.5, "UCB1 should be > exploitation term");
        assert!(score < 2.0, "UCB1 should be reasonable");
    }

    #[test]
    fn test_select_prefers_unvisited() {
        let tree = MCTSTree::new(qft_domain());
        // All roots unvisited -> first one should be selected (all infinite UCB1)
        let selected = tree.select();
        assert!(selected.is_some());
        assert_eq!(selected.unwrap().visit_count, 0);
    }

    #[test]
    fn test_backpropagation() {
        let mut tree = MCTSTree::new(qft_domain());
        let root_id = tree.roots[0].clone();

        tree.backpropagate(&root_id, 0.8, false);
        let node = tree.nodes.get(&root_id).unwrap();
        assert_eq!(node.visit_count, 1);
        assert!((node.total_reward - 0.8).abs() < 1e-10);
        assert_eq!(node.sign_detections, 0);
    }

    #[test]
    fn test_backpropagation_with_sign() {
        let mut tree = MCTSTree::new(qft_domain());
        let root_id = tree.roots[0].clone();

        tree.backpropagate(&root_id, 0.6, true);
        let node = tree.nodes.get(&root_id).unwrap();
        assert_eq!(node.sign_detections, 1);
    }

    #[test]
    fn test_expand_creates_child() {
        let mut tree = MCTSTree::new(qft_domain());
        let root_id = tree.roots[0].clone();

        let child_id = tree.expand(&root_id, EvolutionStrategy::Refinement, vec![]);
        assert!(child_id.is_some());
        assert_eq!(tree.node_count(), 5); // 4 roots + 1 child

        let parent = tree.nodes.get(&root_id).unwrap();
        assert_eq!(parent.children.len(), 1);
    }

    #[test]
    fn test_best_strategy_after_simulations() {
        let mut tree = MCTSTree::new(qft_domain());

        // Simulate: Standard gets low reward, ConstraintInjection gets high
        tree.backpropagate(&tree.roots[0].clone(), 0.2, false);
        tree.backpropagate(&tree.roots[1].clone(), 0.9, false);
        tree.backpropagate(&tree.roots[2].clone(), 0.3, false);
        tree.backpropagate(&tree.roots[3].clone(), 0.1, false);

        let (best, _) = tree.best_strategy().unwrap();
        assert!(
            matches!(best, EvolutionStrategy::ConstraintInjection),
            "ConstraintInjection had highest reward"
        );
    }

    #[test]
    fn test_forge_state_select_and_record() {
        let mut state = MCTSForgeState::new();
        let domain = qft_domain();

        // Select a strategy for a morphism
        let result = state.select_strategy(&domain, "morph-1");
        assert!(result.is_some());

        // There should be a pending simulation
        assert!(state.pending_simulations.contains_key("morph-1"));

        // Record the outcome
        state.record_outcome(&domain, "morph-1", 0.75, false);
        assert!(!state.pending_simulations.contains_key("morph-1"));

        // The tree should have recorded the visit
        let key = format!("{:?}", domain);
        let tree = state.trees.get(&key).unwrap();
        assert_eq!(tree.total_simulations(), 1);
    }

    #[test]
    fn test_mcts_exploration_exploitation_balance() {
        let mut tree = MCTSTree::new(qft_domain());

        // Visit root[0] 100 times with moderate reward
        for _ in 0..100 {
            tree.backpropagate(&tree.roots[0].clone(), 0.5, false);
        }
        // Visit root[1] once with high reward
        tree.backpropagate(&tree.roots[1].clone(), 0.95, false);
        // roots[2] and [3] unvisited

        // Select should prefer unvisited nodes (infinite UCB1)
        let selected = tree.select().unwrap();
        assert_eq!(
            selected.visit_count, 0,
            "Should prefer unvisited node for exploration"
        );
    }

    #[test]
    fn test_sign_bonus_biases_selection() {
        let mut tree = MCTSTree::new(qft_domain());

        // Two strategies with same epistemic reward, but one detects signs
        tree.backpropagate(&tree.roots[0].clone(), 0.5, false);
        tree.backpropagate(&tree.roots[0].clone(), 0.5, false);
        tree.backpropagate(&tree.roots[1].clone(), 0.5, true);
        tree.backpropagate(&tree.roots[1].clone(), 0.5, true);
        // Visit the other roots so they aren't infinite
        tree.backpropagate(&tree.roots[2].clone(), 0.1, false);
        tree.backpropagate(&tree.roots[3].clone(), 0.1, false);

        let node0 = tree.nodes.get(&tree.roots[0]).unwrap();
        let node1 = tree.nodes.get(&tree.roots[1]).unwrap();

        let total_visits = tree.total_simulations();
        let score0 = node0.ucb1(total_visits, tree.exploration_constant);
        let score1 = node1.ucb1(total_visits, tree.exploration_constant);

        assert!(
            score1 > score0,
            "Node with sign detections should have higher UCB1 (sign bonus): {} > {}",
            score1,
            score0
        );
    }

    #[test]
    fn test_child_backpropagation_reaches_root() {
        let mut tree = MCTSTree::new(qft_domain());
        let root_id = tree.roots[0].clone();

        let child_id = tree
            .expand(&root_id, EvolutionStrategy::Refinement, vec![])
            .unwrap();

        tree.backpropagate(&child_id, 0.7, false);

        // Both child and root should have been updated
        let child = tree.nodes.get(&child_id).unwrap();
        assert_eq!(child.visit_count, 1);

        let root = tree.nodes.get(&root_id).unwrap();
        assert_eq!(root.visit_count, 1);
        assert!((root.total_reward - 0.7).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__engine__reasoning__mcts.rs
// --- begin source: omega_engine_v0/mcts.rs bytes=22306 sha256=d08184834f2d2362cd8e933cfb8b52dcab26f404bb79128d208c51b144b74086
//! --- yaml
//! title: mcts
//! file_name: mcts.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/mcts.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! # Monte Carlo Tree Search for Mutation Space Navigation
//!
//! Replaces the rule-based evolution strategy selection in `PromptForge` with
//! an MCTS-guided search through the space of possible morphism mutations.
//!
//! The mutation space is a tree where:
//! - Each **node** is an `(EvolutionStrategy, Vec<AntiMorphismConstraint>)` pair
//! - Each **edge** is a specific constraint mutation applied to the parent
//! - **Reward** is the epistemic value from the resulting morphism execution
//!
//! MCTS uses UCB1 to balance exploration of untried strategies against
//! exploitation of strategies that historically produce high epistemic value.
//!
//! Key invariant: the tree is scoped per-domain (PhysicsDomain). A strategy
//! that works for QFT may be useless for CondensedMatter.

use std::collections::HashMap;
use serde::{Deserialize, Serialize};

use super::forge::EvolutionStrategy;
use super::physics::PhysicsDomain;
use super::trace::AntiMorphismConstraint;

// ---------------------------------------------------------------------------
// 1. MCTSNode — a single node in the mutation search tree
// ---------------------------------------------------------------------------

/// A node in the MCTS mutation tree.
///
/// Each node represents a specific evolution action:
/// `(strategy, constraints)` that was applied to a morphism.
/// Children represent further refinements of that strategy.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MCTSNode {
    /// Unique node identifier
    pub id: String,
    /// The evolution strategy this node represents
    pub strategy: EvolutionStrategy,
    /// Constraints applied at this node (deterministic, not LLM-generated)
    pub constraints: Vec<AntiMorphismConstraint>,
    /// Parent node ID (None for root)
    pub parent_id: Option<String>,
    /// Child node IDs
    pub children: Vec<String>,

    // --- UCB1 statistics ---

    /// Total reward accumulated through this node (sum of epistemic values)
    pub total_reward: f64,
    /// Number of times this node has been visited (simulations through it)
    pub visit_count: u32,
    /// Number of times this node produced a sign-problem detection
    /// (separate counter to weight FSP-relevant paths)
    pub sign_detections: u32,
    /// Whether this node has been fully expanded (all children created)
    pub fully_expanded: bool,
}

impl MCTSNode {
    /// Create a new root node with a given strategy.
    pub fn root(id: &str, strategy: EvolutionStrategy) -> Self {
        Self {
            id: id.to_string(),
            strategy,
            constraints: Vec::new(),
            parent_id: None,
            children: Vec::new(),
            total_reward: 0.0,
            visit_count: 0,
            sign_detections: 0,
            fully_expanded: false,
        }
    }

    /// Create a child node.
    pub fn child(
        id: &str,
        parent_id: &str,
        strategy: EvolutionStrategy,
        constraints: Vec<AntiMorphismConstraint>,
    ) -> Self {
        Self {
            id: id.to_string(),
            strategy,
            constraints,
            parent_id: Some(parent_id.to_string()),
            children: Vec::new(),
            total_reward: 0.0,
            visit_count: 0,
            sign_detections: 0,
            fully_expanded: false,
        }
    }

    /// UCB1 score for this node.
    ///
    /// UCB1 = (Q/N) + C * sqrt(ln(N_parent) / N)
    ///
    /// Where:
    /// - Q = total_reward (epistemic value sum)
    /// - N = visit_count
    /// - N_parent = parent's visit count
    /// - C = exploration constant (sqrt(2) by default, boosted for FSP)
    ///
    /// FSP bonus: nodes that detect sign problems get a bonus term
    /// proportional to their sign detection rate. This biases the search
    /// toward strategies that surface genuine topological obstructions
    /// rather than strategies that produce "nice" but shallow results.
    pub fn ucb1(&self, parent_visits: u32, exploration_constant: f64) -> f64 {
        if self.visit_count == 0 {
            return f64::INFINITY; // Unvisited nodes have infinite priority
        }

        let exploitation = self.total_reward / self.visit_count as f64;
        let exploration = exploration_constant
            * ((parent_visits as f64).ln() / self.visit_count as f64).sqrt();

        // FSP bonus: sign detection rate * 0.5
        let sign_bonus = if self.visit_count > 0 {
            0.5 * (self.sign_detections as f64 / self.visit_count as f64)
        } else {
            0.0
        };

        exploitation + exploration + sign_bonus
    }

    /// Mean reward (exploitation term only).
    pub fn mean_reward(&self) -> f64 {
        if self.visit_count == 0 {
            0.0
        } else {
            self.total_reward / self.visit_count as f64
        }
    }
}

// ---------------------------------------------------------------------------
// 2. MCTSTree — the complete search tree scoped by domain
// ---------------------------------------------------------------------------

/// The MCTS mutation search tree.
///
/// Scoped per `PhysicsDomain`: each domain maintains its own tree
/// because effective mutation strategies differ between QFT, CondMat, etc.
///
/// The tree persists across morphism generations within a forge session,
/// accumulating knowledge about which strategies produce epistemic value.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MCTSTree {
    /// Domain this tree covers
    pub domain: PhysicsDomain,
    /// All nodes indexed by ID
    pub nodes: HashMap<String, MCTSNode>,
    /// Root node IDs (one per base strategy)
    pub roots: Vec<String>,
    /// Exploration constant (default: sqrt(2))
    pub exploration_constant: f64,
    /// Counter for generating unique node IDs
    next_id: u32,
}

impl MCTSTree {
    /// Create a new MCTS tree for a given domain.
    ///
    /// Initializes root nodes for each base `EvolutionStrategy`.
    pub fn new(domain: PhysicsDomain) -> Self {
        let mut tree = Self {
            domain,
            nodes: HashMap::new(),
            roots: Vec::new(),
            exploration_constant: std::f64::consts::SQRT_2,
            next_id: 0,
        };

        // Create root nodes for each base strategy
        let strategies = [
            EvolutionStrategy::Standard,
            EvolutionStrategy::ConstraintInjection,
            EvolutionStrategy::OrthonormalRotation,
            EvolutionStrategy::Refinement,
        ];

        for strategy in strategies {
            let id = tree.mint_id();
            let node = MCTSNode::root(&id, strategy);
            tree.roots.push(id.clone());
            tree.nodes.insert(id, node);
        }

        tree
    }

    /// Generate a unique node ID.
    fn mint_id(&mut self) -> String {
        let id = format!("mcts-{}", self.next_id);
        self.next_id += 1;
        id
    }

    /// **SELECT**: Choose the most promising leaf node via UCB1 tree policy.
    ///
    /// Starting from the virtual root (comparing all root nodes), descend
    /// the tree by always choosing the child with the highest UCB1 score.
    /// Stop when we reach a node that is not fully expanded or is a leaf.
    pub fn select(&self) -> Option<&MCTSNode> {
        if self.roots.is_empty() {
            return None;
        }

        // Select best root by UCB1 (use total tree visits as "parent visits")
        let total_visits: u32 = self.roots.iter()
            .filter_map(|id| self.nodes.get(id))
            .map(|n| n.visit_count)
            .sum();

        // If total_visits is 0, pick first unvisited root
        let parent_visits = total_visits.max(1);

        let mut current = self.roots.iter()
            .filter_map(|id| self.nodes.get(id))
            .max_by(|a, b| {
                a.ucb1(parent_visits, self.exploration_constant)
                    .partial_cmp(&b.ucb1(parent_visits, self.exploration_constant))
                    .unwrap_or(std::cmp::Ordering::Equal)
            })?;

        // Descend the tree following UCB1
        loop {
            if current.children.is_empty() || !current.fully_expanded {
                return Some(current);
            }

            let next = current.children.iter()
                .filter_map(|id| self.nodes.get(id))
                .max_by(|a, b| {
                    a.ucb1(current.visit_count, self.exploration_constant)
                        .partial_cmp(&b.ucb1(current.visit_count, self.exploration_constant))
                        .unwrap_or(std::cmp::Ordering::Equal)
                });

            match next {
                Some(n) => current = n,
                None => return Some(current),
            }
        }
    }

    /// **EXPAND**: Create a child node from a parent with a new constraint.
    ///
    /// Returns the new child's ID.
    pub fn expand(
        &mut self,
        parent_id: &str,
        strategy: EvolutionStrategy,
        constraints: Vec<AntiMorphismConstraint>,
    ) -> Option<String> {
        let child_id = self.mint_id();
        let child = MCTSNode::child(&child_id, parent_id, strategy, constraints);
        self.nodes.insert(child_id.clone(), child);

        if let Some(parent) = self.nodes.get_mut(parent_id) {
            parent.children.push(child_id.clone());
        }

        Some(child_id)
    }

    /// **BACKPROPAGATE**: Update statistics from a leaf back to the root.
    ///
    /// After a simulation (morphism execution), propagate the reward
    /// (epistemic value) back up the tree.
    pub fn backpropagate(&mut self, node_id: &str, reward: f64, sign_detected: bool) {
        let mut current_id = Some(node_id.to_string());

        while let Some(id) = current_id {
            if let Some(node) = self.nodes.get_mut(&id) {
                node.visit_count += 1;
                node.total_reward += reward;
                if sign_detected {
                    node.sign_detections += 1;
                }
                current_id = node.parent_id.clone();
            } else {
                break;
            }
        }
    }

    /// Mark a node as fully expanded (all possible children have been created).
    pub fn mark_expanded(&mut self, node_id: &str) {
        if let Some(node) = self.nodes.get_mut(node_id) {
            node.fully_expanded = true;
        }
    }

    /// Get the best strategy from accumulated experience.
    ///
    /// Unlike `select()` (which uses UCB1 for exploration), this uses
    /// pure exploitation: the root with the highest mean reward.
    /// Used when the forge needs a "final answer" strategy.
    pub fn best_strategy(&self) -> Option<(&EvolutionStrategy, Vec<AntiMorphismConstraint>)> {
        self.roots.iter()
            .filter_map(|id| self.nodes.get(id))
            .filter(|n| n.visit_count > 0)
            .max_by(|a, b| {
                a.mean_reward()
                    .partial_cmp(&b.mean_reward())
                    .unwrap_or(std::cmp::Ordering::Equal)
            })
            .map(|n| (&n.strategy, n.constraints.clone()))
    }

    /// Get strategy recommendation from MCTS selection.
    ///
    /// Returns `(strategy, constraints, node_id)` for the forge to use.
    /// The `node_id` should be passed back to `backpropagate()` after
    /// the morphism execution produces a result.
    pub fn recommend(&self) -> Option<(EvolutionStrategy, Vec<AntiMorphismConstraint>, String)> {
        let node = self.select()?;
        Some((node.strategy.clone(), node.constraints.clone(), node.id.clone()))
    }

    /// Total simulations across all roots.
    pub fn total_simulations(&self) -> u32 {
        self.roots.iter()
            .filter_map(|id| self.nodes.get(id))
            .map(|n| n.visit_count)
            .sum()
    }

    /// Number of nodes in the tree.
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }
}

// ---------------------------------------------------------------------------
// 3. MCTSForgeIntegration — bridge between MCTS and PromptForge
// ---------------------------------------------------------------------------

/// Per-domain MCTS trees managed by the forge.
///
/// The forge holds one `MCTSTree` per active `PhysicsDomain`.
/// When `observe_outcome` triggers an `Evolve` action, the forge
/// consults the MCTS tree for the relevant domain instead of using
/// the hardcoded rule-based strategy selection.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct MCTSForgeState {
    /// One MCTS tree per active domain
    pub trees: HashMap<String, MCTSTree>,
    /// Pending node IDs awaiting backpropagation (morphism_id → mcts_node_id)
    pub pending_simulations: HashMap<String, String>,
}

impl MCTSForgeState {
    pub fn new() -> Self {
        Self {
            trees: HashMap::new(),
            pending_simulations: HashMap::new(),
        }
    }

    /// Get or create the MCTS tree for a domain.
    pub fn tree_for(&mut self, domain: &PhysicsDomain) -> &mut MCTSTree {
        let key = format!("{:?}", domain);
        self.trees.entry(key).or_insert_with(|| MCTSTree::new(domain.clone()))
    }

    /// Select strategy via MCTS for a given domain.
    ///
    /// Returns `(strategy, constraints)` and records the pending simulation
    /// so the result can be backpropagated when the outcome arrives.
    pub fn select_strategy(
        &mut self,
        domain: &PhysicsDomain,
        morphism_id: &str,
    ) -> Option<(EvolutionStrategy, Vec<AntiMorphismConstraint>)> {
        let tree = self.tree_for(domain);
        let (strategy, constraints, node_id) = tree.recommend()?;
        self.pending_simulations.insert(morphism_id.to_string(), node_id);
        Some((strategy, constraints))
    }

    /// Backpropagate outcome reward for a completed morphism execution.
    pub fn record_outcome(
        &mut self,
        domain: &PhysicsDomain,
        morphism_id: &str,
        reward: f64,
        sign_detected: bool,
    ) {
        if let Some(node_id) = self.pending_simulations.remove(morphism_id) {
            let key = format!("{:?}", domain);
            if let Some(tree) = self.trees.get_mut(&key) {
                tree.backpropagate(&node_id, reward, sign_detected);
            }
        }
    }

    /// Expand a node in the domain tree with a new constraint-strategy pair.
    pub fn expand(
        &mut self,
        domain: &PhysicsDomain,
        parent_node_id: &str,
        strategy: EvolutionStrategy,
        constraints: Vec<AntiMorphismConstraint>,
    ) -> Option<String> {
        let key = format!("{:?}", domain);
        self.trees.get_mut(&key)?.expand(parent_node_id, strategy, constraints)
    }
}

// ---------------------------------------------------------------------------
// 4. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prompt::physics::{PhysicsDomain, QFTSubfield};

    fn qft_domain() -> PhysicsDomain {
        PhysicsDomain::QuantumFieldTheory {
            subfield: QFTSubfield::Perturbative,
        }
    }

    #[test]
    fn test_tree_initialization() {
        let tree = MCTSTree::new(qft_domain());
        assert_eq!(tree.roots.len(), 4); // Standard, ConstraintInjection, OrthonormalRotation, Refinement
        assert_eq!(tree.node_count(), 4);
        assert_eq!(tree.total_simulations(), 0);
    }

    #[test]
    fn test_ucb1_unvisited_is_infinite() {
        let node = MCTSNode::root("test", EvolutionStrategy::Standard);
        assert_eq!(node.ucb1(10, std::f64::consts::SQRT_2), f64::INFINITY);
    }

    #[test]
    fn test_ucb1_visited_node() {
        let mut node = MCTSNode::root("test", EvolutionStrategy::Standard);
        node.visit_count = 10;
        node.total_reward = 5.0;

        let score = node.ucb1(100, std::f64::consts::SQRT_2);
        // exploitation = 5/10 = 0.5
        // exploration = sqrt(2) * sqrt(ln(100)/10) ≈ 1.414 * sqrt(0.4605) ≈ 0.96
        assert!(score > 0.5, "UCB1 should be > exploitation term");
        assert!(score < 2.0, "UCB1 should be reasonable");
    }

    #[test]
    fn test_select_prefers_unvisited() {
        let tree = MCTSTree::new(qft_domain());
        // All roots unvisited → first one should be selected (all infinite UCB1)
        let selected = tree.select();
        assert!(selected.is_some());
        assert_eq!(selected.unwrap().visit_count, 0);
    }

    #[test]
    fn test_backpropagation() {
        let mut tree = MCTSTree::new(qft_domain());
        let root_id = tree.roots[0].clone();

        tree.backpropagate(&root_id, 0.8, false);
        let node = tree.nodes.get(&root_id).unwrap();
        assert_eq!(node.visit_count, 1);
        assert!((node.total_reward - 0.8).abs() < 1e-10);
        assert_eq!(node.sign_detections, 0);
    }

    #[test]
    fn test_backpropagation_with_sign() {
        let mut tree = MCTSTree::new(qft_domain());
        let root_id = tree.roots[0].clone();

        tree.backpropagate(&root_id, 0.6, true);
        let node = tree.nodes.get(&root_id).unwrap();
        assert_eq!(node.sign_detections, 1);
    }

    #[test]
    fn test_expand_creates_child() {
        let mut tree = MCTSTree::new(qft_domain());
        let root_id = tree.roots[0].clone();

        let child_id = tree.expand(&root_id, EvolutionStrategy::Refinement, vec![]);
        assert!(child_id.is_some());
        assert_eq!(tree.node_count(), 5); // 4 roots + 1 child

        let parent = tree.nodes.get(&root_id).unwrap();
        assert_eq!(parent.children.len(), 1);
    }

    #[test]
    fn test_best_strategy_after_simulations() {
        let mut tree = MCTSTree::new(qft_domain());

        // Simulate: Standard gets low reward, ConstraintInjection gets high
        tree.backpropagate(&tree.roots[0].clone(), 0.2, false);
        tree.backpropagate(&tree.roots[1].clone(), 0.9, false);
        tree.backpropagate(&tree.roots[2].clone(), 0.3, false);
        tree.backpropagate(&tree.roots[3].clone(), 0.1, false);

        let (best, _) = tree.best_strategy().unwrap();
        assert!(
            matches!(best, EvolutionStrategy::ConstraintInjection),
            "ConstraintInjection had highest reward"
        );
    }

    #[test]
    fn test_forge_state_select_and_record() {
        let mut state = MCTSForgeState::new();
        let domain = qft_domain();

        // Select a strategy for a morphism
        let result = state.select_strategy(&domain, "morph-1");
        assert!(result.is_some());

        // There should be a pending simulation
        assert!(state.pending_simulations.contains_key("morph-1"));

        // Record the outcome
        state.record_outcome(&domain, "morph-1", 0.75, false);
        assert!(!state.pending_simulations.contains_key("morph-1"));

        // The tree should have recorded the visit
        let key = format!("{:?}", domain);
        let tree = state.trees.get(&key).unwrap();
        assert_eq!(tree.total_simulations(), 1);
    }

    #[test]
    fn test_mcts_exploration_exploitation_balance() {
        let mut tree = MCTSTree::new(qft_domain());

        // Visit root[0] 100 times with moderate reward
        for _ in 0..100 {
            tree.backpropagate(&tree.roots[0].clone(), 0.5, false);
        }
        // Visit root[1] once with high reward
        tree.backpropagate(&tree.roots[1].clone(), 0.95, false);
        // roots[2] and [3] unvisited

        // Select should prefer unvisited nodes (infinite UCB1)
        let selected = tree.select().unwrap();
        assert_eq!(selected.visit_count, 0, "Should prefer unvisited node for exploration");
    }

    #[test]
    fn test_sign_bonus_biases_selection() {
        let mut tree = MCTSTree::new(qft_domain());

        // Two strategies with same epistemic reward, but one detects signs
        tree.backpropagate(&tree.roots[0].clone(), 0.5, false);
        tree.backpropagate(&tree.roots[0].clone(), 0.5, false);
        tree.backpropagate(&tree.roots[1].clone(), 0.5, true);
        tree.backpropagate(&tree.roots[1].clone(), 0.5, true);
        // Visit the other roots so they aren't infinite
        tree.backpropagate(&tree.roots[2].clone(), 0.1, false);
        tree.backpropagate(&tree.roots[3].clone(), 0.1, false);

        let node0 = tree.nodes.get(&tree.roots[0]).unwrap();
        let node1 = tree.nodes.get(&tree.roots[1]).unwrap();

        let total_visits = tree.total_simulations();
        let score0 = node0.ucb1(total_visits, tree.exploration_constant);
        let score1 = node1.ucb1(total_visits, tree.exploration_constant);

        assert!(
            score1 > score0,
            "Node with sign detections should have higher UCB1 (sign bonus): {} > {}",
            score1, score0
        );
    }

    #[test]
    fn test_child_backpropagation_reaches_root() {
        let mut tree = MCTSTree::new(qft_domain());
        let root_id = tree.roots[0].clone();

        let child_id = tree.expand(&root_id, EvolutionStrategy::Refinement, vec![]).unwrap();

        tree.backpropagate(&child_id, 0.7, false);

        // Both child and root should have been updated
        let child = tree.nodes.get(&child_id).unwrap();
        assert_eq!(child.visit_count, 1);

        let root = tree.nodes.get(&root_id).unwrap();
        assert_eq!(root.visit_count, 1);
        assert!((root.total_reward - 0.7).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0/mcts.rs
