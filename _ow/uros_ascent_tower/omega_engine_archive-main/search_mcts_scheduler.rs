use serde::{Deserialize, Serialize};
use std::collections::HashSet;

use crate::obstruction_engine::contracts::types::contract_mcts::OperadicMarkovCoalgebra;
use crate::obstruction_engine::searches::search_mcts_bisimulation::BisimulationTracker;
use crate::obstruction_engine::types::architecture_loop::ArchitectureLoop;
use crate::obstruction_engine::types::mcts_scheduler::{NodeId, TowerState};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ArchitectureNode {
    pub id: NodeId,
    pub state: TowerState,
    pub parent_ids: Vec<NodeId>,
    pub children_ids: Vec<NodeId>,
    pub untried_futures: Vec<TowerState>,
}

impl ArchitectureNode {
    pub fn new(
        id: NodeId,
        state: TowerState,
        parent_id: Option<NodeId>,
        futures: Vec<TowerState>,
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
        }
    }

    pub fn is_fully_expanded(&self) -> bool {
        self.untried_futures.is_empty()
    }
}

pub struct GlobalSearchController<C: OperadicMarkovCoalgebra<State = TowerState>> {
    pub coalgebra: C,
    pub arena: Vec<ArchitectureNode>,
    pub bisimulation_tracker: BisimulationTracker,
    pub root_id: NodeId,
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
            discovered_loops: Vec::new(),
        }
    }

    /// Find the next unexpanded node (FIFO order, no policy).
    pub fn next_expandable_node(&self) -> Option<NodeId> {
        self.arena
            .iter()
            .find(|n| !n.is_fully_expanded())
            .map(|n| n.id)
    }

    /// Expand one untried future from the given node.
    /// Returns the new node id if expansion succeeded.
    /// Purely structural — no ranking, no probabilities.
    pub fn expand_one(&mut self, node_id: NodeId) -> Option<NodeId> {
        let child_state = {
            let node = &mut self.arena[node_id];
            node.untried_futures.pop()?
        };

        let child_futures = self.coalgebra.generate_futures(&child_state);
        let coinductive_hash = child_state.compute_coinductive_hash(&child_futures);

        let new_id = self.arena.len();

        let new_node = ArchitectureNode::new(new_id, child_state, Some(node_id), child_futures);
        self.arena.push(new_node);
        self.arena[node_id].children_ids.push(new_id);

        if let Some(canonical_id) = self.bisimulation_tracker.representative(coinductive_hash) {
            // DIAGNOSTIC ONLY: Record structural equivalence relationship, but DO NOT stop expansion.
            if self.is_ancestor(canonical_id, node_id) {
                self.discovered_loops.push(ArchitectureLoop {
                    basepoint: self.arena[canonical_id].state.state_id.clone(),
                    path_states: vec![
                        self.arena[canonical_id].state.state_id.clone(),
                        self.arena[new_id].state.state_id.clone(),
                    ],
                    operations: vec!["bisimulation_cycle_diagnostic".to_string()],
                });
            }
        } else {
            self.bisimulation_tracker.register(coinductive_hash, new_id);
        }

        Some(new_id)
    }

    /// Expand ALL untried futures from the given node deterministically.
    /// Returns the ids of all newly created nodes.
    pub fn expand_node(&mut self, node_id: NodeId) -> Vec<NodeId> {
        let mut new_ids = Vec::new();
        while !self.arena[node_id].is_fully_expanded() {
            if let Some(new_id) = self.expand_one(node_id) {
                new_ids.push(new_id);
            }
        }
        new_ids
    }

    pub fn operadic_splice(&mut self, leaf_ids: &[NodeId]) -> Option<NodeId> {
        let child_ptrs: Vec<&TowerState> =
            leaf_ids.iter().map(|&id| &self.arena[id].state).collect();

        let mut futures = self.coalgebra.gamma_splice(&child_ptrs);
        if futures.is_empty() {
            return None;
        }

        let merged_state = futures.remove(0);
        let coinductive_hash = merged_state.compute_coinductive_hash(&[]);

        let mut new_id = self.arena.len();

        let new_node = ArchitectureNode::new(new_id, merged_state, Some(leaf_ids[0]), futures);
        self.arena.push(new_node);

        for &leaf_id in leaf_ids {
            self.arena[leaf_id].children_ids.push(new_id);
            if !self.arena[new_id].parent_ids.contains(&leaf_id) {
                self.arena[new_id].parent_ids.push(leaf_id);
            }
        }

        if let Some(canonical_id) = self.bisimulation_tracker.representative(coinductive_hash) {
            // Diagnostic linking only
            self.arena[new_id].parent_ids.push(canonical_id);
        } else {
            self.bisimulation_tracker.register(coinductive_hash, new_id);
        }

        Some(new_id)
    }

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
}
