//! Alternating-projection candidate proposal tree.
//!
//! This module keeps the historical public MCTS names, but it no longer
//! evaluates Phi, computes local utilities, applies UCB policy, or gates
//! candidates. It only expands states through structural proposal actions.
//! Descent evaluation lives outside this generator module.

use std::collections::HashMap;

use crate::obstruction_engine::searches::search_mcts_distributed_coordinator::{
    DistributedAction, DistributedProposalCoordinator,
};
use crate::obstruction_engine::types::alternating_projection_dtos::{
    AlternatingProjectionConfig, MultiScaleSystem,
};

/// Configuration for structural candidate proposal.
#[derive(Debug, Clone)]
pub struct UnsatMCTSConfig {
    /// Maximum proposal loop iterations.
    pub max_iterations: usize,
    /// Maximum tree depth.
    pub max_depth: usize,
    /// Optional cap on structural edge proposals per expansion.
    pub max_structural_actions: usize,
}

impl Default for UnsatMCTSConfig {
    fn default() -> Self {
        Self {
            max_iterations: 1000,
            max_depth: 50,
            max_structural_actions: 256,
        }
    }
}

/// A node in the proposal tree over alternating-projection loop states.
#[derive(Debug, Clone)]
pub struct LegacyMctsOperatorDagNode {
    pub id: String,
    pub state: MultiScaleSystem,
    pub action_taken: Option<DistributedAction>,
    pub children: Vec<String>,
    pub parent_id: Option<String>,
    pub visit_count: u32,
    pub depth: usize,
}

impl LegacyMctsOperatorDagNode {
    pub fn new(
        id: String,
        state: MultiScaleSystem,
        action_taken: Option<DistributedAction>,
        parent_id: Option<String>,
        depth: usize,
    ) -> Self {
        Self {
            id,
            state,
            action_taken,
            children: Vec::new(),
            parent_id,
            visit_count: 0,
            depth,
        }
    }
}

/// Proposal tree over alternating-projection states.
pub struct LegacyMctsOperatorDagEngine {
    pub nodes: HashMap<String, LegacyMctsOperatorDagNode>,
    pub root_id: String,
    pub config: UnsatMCTSConfig,
    node_counter: usize,
}

impl LegacyMctsOperatorDagEngine {
    pub fn new(seed_state: MultiScaleSystem, config: UnsatMCTSConfig) -> Self {
        let mut nodes = HashMap::new();
        let root_id = "root".to_string();

        nodes.insert(
            root_id.clone(),
            LegacyMctsOperatorDagNode::new(root_id.clone(), seed_state, None, None, 0),
        );

        Self {
            nodes,
            root_id,
            config,
            node_counter: 1,
        }
    }

    fn mint_id(&mut self) -> String {
        let id = format!("node_{}", self.node_counter);
        self.node_counter += 1;
        id
    }

    /// Select the next expandable leaf by deterministic tree order.
    pub fn select(&self) -> String {
        let mut stack = vec![self.root_id.clone()];

        while let Some(id) = stack.pop() {
            let Some(node) = self.nodes.get(&id) else {
                continue;
            };

            if node.children.is_empty() && node.depth < self.config.max_depth {
                return id;
            }

            node.children
                .iter()
                .rev()
                .for_each(|child| stack.push(child.clone()));
        }

        self.root_id.clone()
    }

    fn proposal_actions(&self, state: &MultiScaleSystem) -> Vec<DistributedAction> {
        let mut actions = vec![DistributedAction::NumericRepair];

        if let Some(level) = state.levels.first() {
            let edge_count = level.poset.edge_count();
            let limit = edge_count.min(self.config.max_structural_actions);

            (0..limit).for_each(|edge_idx| {
                actions.push(DistributedAction::StructuralLift(edge_idx));
            });
        }

        actions
    }

    /// Expand a leaf into raw candidate states.
    pub fn expand(
        &mut self,
        node_id: String,
        _ap_config: &AlternatingProjectionConfig,
        coordinator: &mut DistributedProposalCoordinator,
    ) -> Vec<String> {
        let (base_state, parent_depth) = {
            let Some(node) = self.nodes.get(&node_id) else {
                return vec![];
            };

            if node.depth >= self.config.max_depth {
                return vec![];
            }

            (node.state.clone(), node.depth)
        };

        let actions = self.proposal_actions(&base_state);
        let results = coordinator.dispatch_collect(&base_state, actions);

        let child_ids: Vec<String> = results
            .into_iter()
            .map(|result| {
                let child_id = self.mint_id();
                let child_node = LegacyMctsOperatorDagNode::new(
                    child_id.clone(),
                    result.evolved_state,
                    Some(result.action),
                    Some(node_id.clone()),
                    parent_depth + 1,
                );

                self.nodes.insert(child_id.clone(), child_node);
                child_id
            })
            .collect();

        if let Some(parent) = self.nodes.get_mut(&node_id) {
            parent.children.extend(child_ids.clone());
        }

        child_ids
    }

    /// Mark proposal provenance without computing local acceptance signals.
    pub fn backpropagate(&mut self, leaf_id: &str) {
        let mut current_opt: Option<String> = Some(leaf_id.to_string());

        while let Some(current_id) = current_opt {
            match self.nodes.get_mut(&current_id) {
                Some(node) => {
                    node.visit_count += 1;
                    current_opt = node.parent_id.clone();
                }
                None => break,
            }
        }
    }

    /// Run bounded proposal expansion and return the last expanded leaf.
    pub fn run_search(
        &mut self,
        ap_config: &AlternatingProjectionConfig,
        coordinator: &mut DistributedProposalCoordinator,
    ) -> String {
        let mut last_leaf = self.root_id.clone();

        for _ in 0..self.config.max_iterations {
            let selected = self.select();
            let children = self.expand(selected.clone(), ap_config, coordinator);

            if children.is_empty() {
                self.backpropagate(&selected);
                last_leaf = selected;
                break;
            }

            children.iter().for_each(|child_id| {
                self.backpropagate(child_id);
            });

            if let Some(child) = children.last() {
                last_leaf = child.clone();
            }
        }

        last_leaf
    }

    /// Get the action path from root to a leaf.
    pub fn best_action_path(&self, leaf_id: &str) -> Vec<DistributedAction> {
        self.action_path(leaf_id)
    }

    /// Get the action path from root to a leaf.
    pub fn action_path(&self, leaf_id: &str) -> Vec<DistributedAction> {
        let mut path = Vec::new();
        let mut current: Option<&str> = Some(leaf_id);

        while let Some(id) = current {
            match self.nodes.get(id) {
                Some(node) => {
                    if let Some(ref action) = node.action_taken {
                        path.push(action.clone());
                    }
                    current = node.parent_id.as_deref();
                }
                None => break,
            }
        }

        path.reverse();
        path
    }

    /// Total nodes in the tree.
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Compatibility shim: terminal detection belongs to the evaluator.
    pub fn found_diamond(&self, _leaf_id: &str) -> bool {
        false
    }
}
