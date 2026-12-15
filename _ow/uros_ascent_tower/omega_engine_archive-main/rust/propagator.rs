// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__propagator.rs bytes=12992 sha256=6fd283372274ca744e9944c1a014611a94eb6c93cd463319ca2fd89b1cc5c0bf
//! --- yaml
//! title: Propagator
//! file_name: propagator.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l029/propagator.rs
//! lambda: L029
//! tower_address: ascent/lambdas/l029/propagator.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: 205bf3bdf623d3735996ce3933681916df29866b7ed77edeb94f540ab64d6383
//! version: 1
//! ---
//! # ⚠ MISPLACED MODULE — This is Meta-05 (Absolute Orchestrator), NOT a Lambda.
//! # ======================================================================
//! # This module computes transition amplitudes over ReasoningGraph by
//! # enumerating all directed paths and computing exp(-S * tau).
//! # Meta Test: ReasoningGraph contains ReasoningNodes with l1_obstruction
//! # (a lambda output). Its input IS populated by lambda outputs → Meta.
//! # It depends on `engine::reasoning::reasoning_graph::ReasoningGraph`.
//! # TARGET META: Meta-05 (Absolute Orchestrator / Prospero), specifically
//! # kernel 5 "Absolute-Routing" — routes between proof states.
//! # Flagged by audit 2026-03-16.
//! # ======================================================================

//! # Propagator — Transition Amplitudes Over ReasoningGraph
//!
//! Computes how "reachable" one proof state is from another by summing
//! over all directed paths, weighting each by an action functional.
//!
//! Classical limit: K(s1, s2) = exp(-S * tau)
//! where S is the path action (sum of L1 obstructions along edges)
//! and tau is a global coupling constant (default 1.0).
//!
//! API mirrors the Python implementation in
//! `anomalon_kernel/omega_py/bridges/propagator.py`.

use std::collections::{HashSet, VecDeque};
use uuid::Uuid;

use crate::ascent::engine::reasoning::reasoning_graph::ReasoningGraph;

// ---------------------------------------------------------------------------
// PathResult
// ---------------------------------------------------------------------------

/// A single directed path through the graph with its computed action.
#[derive(Clone, Debug, PartialEq)]
pub struct PathResult {
    pub node_ids: Vec<Uuid>,
    pub action: f64,
}

// ---------------------------------------------------------------------------
// Propagator
// ---------------------------------------------------------------------------

/// Transition amplitude calculator over a ReasoningGraph.
pub struct Propagator<'a> {
    graph: &'a ReasoningGraph,
    tau: f64,
}

impl<'a> Propagator<'a> {
    pub fn new(graph: &'a ReasoningGraph, tau: f64) -> Self {
        Self { graph, tau }
    }

    pub fn with_default_tau(graph: &'a ReasoningGraph) -> Self {
        Self::new(graph, 1.0)
    }

    // -- kernel (Green's function) -------------------------------------------

    /// Compute the propagator kernel K(source, target).
    ///
    /// K(s, s) = 1.0  (self-propagation).
    /// K(s, t) = 0.0  if t is unreachable from s.
    /// Otherwise, K(s, t) = sum_over_paths(s, t).
    pub fn kernel(&self, source: Uuid, target: Uuid) -> f64 {
        if source == target {
            return 1.0;
        }
        if !self.is_reachable(source, target) {
            return 0.0;
        }
        self.sum_over_paths(source, target)
    }

    // -- shortest path -------------------------------------------------------

    /// Return the shortest directed path from source to target (BFS).
    ///
    /// Returns empty Vec if unreachable.
    pub fn shortest_path(&self, source: Uuid, target: Uuid) -> Vec<Uuid> {
        if source == target {
            return vec![source];
        }

        let mut visited = HashSet::new();
        let mut queue: VecDeque<Vec<Uuid>> = VecDeque::new();
        queue.push_back(vec![source]);

        while let Some(path) = queue.pop_front() {
            let current = *path.last().unwrap();

            if current == target {
                return path;
            }

            if visited.contains(&current) {
                continue;
            }
            visited.insert(current);

            if let Some(node) = self.graph.get(&current) {
                for &child_id in &node.children {
                    if !visited.contains(&child_id) {
                        let mut new_path = path.clone();
                        new_path.push(child_id);
                        queue.push_back(new_path);
                    }
                }
            }
        }

        Vec::new()
    }

    // -- path action ---------------------------------------------------------

    /// Compute the action along a path (sum of L1 obstructions).
    ///
    /// Nodes with NaN obstruction contribute 0.0 to the action.
    pub fn path_action(&self, node_ids: &[Uuid]) -> f64 {
        let mut total = 0.0;
        for nid in node_ids {
            if let Some(node) = self.graph.get(nid) {
                let l1 = node.l1_obstruction;
                if !l1.is_nan() {
                    total += l1;
                }
            }
        }
        total
    }

    // -- amplitude -----------------------------------------------------------

    /// Compute the dominant (shortest-path) amplitude.
    ///
    /// Returns exp(-S * tau) where S is the action along the shortest path.
    pub fn amplitude(&self, source: Uuid, target: Uuid) -> f64 {
        if source == target {
            return 1.0;
        }
        let path = self.shortest_path(source, target);
        if path.is_empty() {
            return 0.0;
        }
        let action = self.path_action(&path);
        (-action * self.tau).exp()
    }

    // -- all paths -----------------------------------------------------------

    /// Enumerate all simple directed paths from source to target.
    ///
    /// Depth-limited to `max_depth` to prevent explosion in dense graphs.
    pub fn all_paths(&self, source: Uuid, target: Uuid, max_depth: usize) -> Vec<PathResult> {
        if source == target {
            return vec![PathResult {
                node_ids: vec![source],
                action: 0.0,
            }];
        }

        let mut results = Vec::new();
        let mut visited = HashSet::new();
        let mut path = vec![source];
        self.dfs_paths(
            source,
            target,
            &mut visited,
            &mut path,
            &mut results,
            max_depth,
        );
        results
    }

    fn dfs_paths(
        &self,
        current: Uuid,
        target: Uuid,
        visited: &mut HashSet<Uuid>,
        path: &mut Vec<Uuid>,
        results: &mut Vec<PathResult>,
        max_depth: usize,
    ) {
        if path.len() > max_depth {
            return;
        }
        if current == target {
            results.push(PathResult {
                node_ids: path.clone(),
                action: self.path_action(path),
            });
            return;
        }

        visited.insert(current);
        if let Some(node) = self.graph.get(&current) {
            let children: Vec<Uuid> = node.children.clone();
            for child_id in children {
                if !visited.contains(&child_id) {
                    path.push(child_id);
                    self.dfs_paths(child_id, target, visited, path, results, max_depth);
                    path.pop();
                }
            }
        }
        visited.remove(&current);
    }

    // -- sum over paths (partition function) ----------------------------------

    /// Compute the full propagator by summing over all paths.
    ///
    /// K(s, t) = sum_{paths p: s->t} exp(-S(p) * tau)
    pub fn sum_over_paths(&self, source: Uuid, target: Uuid) -> f64 {
        let paths = self.all_paths(source, target, 50);
        if paths.is_empty() {
            return 0.0;
        }
        paths.iter().map(|p| (-p.action * self.tau).exp()).sum()
    }

    // -- internal helpers ----------------------------------------------------

    fn is_reachable(&self, source: Uuid, target: Uuid) -> bool {
        let mut visited = HashSet::new();
        let mut queue = VecDeque::new();
        queue.push_back(source);

        while let Some(current) = queue.pop_front() {
            if current == target {
                return true;
            }
            if visited.contains(&current) {
                continue;
            }
            visited.insert(current);
            if let Some(node) = self.graph.get(&current) {
                for &child_id in &node.children {
                    queue.push_back(child_id);
                }
            }
        }
        false
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::engine::reasoning::reasoning_graph::{NodeType, ReasoningNode};

    fn make_node(l1: f64) -> ReasoningNode {
        ReasoningNode {
            id: Uuid::new_v4(),
            content: "test".to_string(),
            node_type: NodeType::Prompt,
            parents: Vec::new(),
            children: Vec::new(),
            l1_obstruction: l1,
            failures: Vec::new(),
            metadata: std::collections::HashMap::new(),
        }
    }

    fn chain_graph(n: usize, l1: f64) -> (ReasoningGraph, Vec<Uuid>) {
        let mut g = ReasoningGraph::new();
        let mut ids = Vec::new();
        for _ in 0..n {
            let node = make_node(l1);
            let id = g.insert(node);
            ids.push(id);
        }
        for i in 0..n - 1 {
            g.connect(ids[i], ids[i + 1]);
        }
        (g, ids)
    }

    #[test]
    fn test_self_propagation() {
        let (g, ids) = chain_graph(3, 0.1);
        let prop = Propagator::with_default_tau(&g);
        assert_eq!(prop.kernel(ids[0], ids[0]), 1.0);
    }

    #[test]
    fn test_disconnected_nodes() {
        let mut g = ReasoningGraph::new();
        let a = g.insert(make_node(0.0));
        let b = g.insert(make_node(0.0));
        let prop = Propagator::with_default_tau(&g);
        assert_eq!(prop.kernel(a, b), 0.0);
    }

    #[test]
    fn test_chain_shortest_path() {
        let (g, ids) = chain_graph(3, 0.1);
        let prop = Propagator::with_default_tau(&g);
        let path = prop.shortest_path(ids[0], ids[2]);
        assert_eq!(path.len(), 3);
    }

    #[test]
    fn test_chain_amplitude() {
        let (g, ids) = chain_graph(3, 0.1);
        let prop = Propagator::with_default_tau(&g);
        let amp = prop.amplitude(ids[0], ids[2]);
        let expected = (-0.3_f64).exp();
        assert!((amp - expected).abs() < 1e-10);
    }

    #[test]
    fn test_diamond_two_paths() {
        let mut g = ReasoningGraph::new();
        let a = g.insert(make_node(0.1));
        let b = g.insert(make_node(0.2));
        let c = g.insert(make_node(0.3));
        let d = g.insert(make_node(0.1));
        g.connect(a, b);
        g.connect(a, c);
        g.connect(b, d);
        g.connect(c, d);

        let prop = Propagator::with_default_tau(&g);
        let paths = prop.all_paths(a, d, 50);
        assert_eq!(paths.len(), 2);
    }

    #[test]
    fn test_diamond_sum_over_paths() {
        let mut g = ReasoningGraph::new();
        let a = g.insert(make_node(0.1));
        let b = g.insert(make_node(0.2));
        let c = g.insert(make_node(0.3));
        let d = g.insert(make_node(0.1));
        g.connect(a, b);
        g.connect(a, c);
        g.connect(b, d);
        g.connect(c, d);

        let prop = Propagator::with_default_tau(&g);
        let total = prop.sum_over_paths(a, d);
        let expected = (-0.4_f64).exp() + (-0.5_f64).exp();
        assert!((total - expected).abs() < 1e-10);
    }

    #[test]
    fn test_tau_zero_gives_path_count() {
        let mut g = ReasoningGraph::new();
        let a = g.insert(make_node(0.1));
        let b = g.insert(make_node(0.2));
        let c = g.insert(make_node(0.3));
        let d = g.insert(make_node(0.1));
        g.connect(a, b);
        g.connect(a, c);
        g.connect(b, d);
        g.connect(c, d);

        let prop = Propagator::new(&g, 0.0);
        let total = prop.sum_over_paths(a, d);
        assert!((total - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_reverse_direction_disconnected() {
        let mut g = ReasoningGraph::new();
        let a = g.insert(make_node(0.0));
        let b = g.insert(make_node(0.0));
        g.connect(a, b);

        let prop = Propagator::with_default_tau(&g);
        assert_eq!(prop.kernel(b, a), 0.0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__propagator.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__propagator.rs bytes=9093 sha256=61342ff1afe92bac94da12bd0e66085fcbc077c5343f4fc8d17e27c7aef0eb9f


use std::collections::{HashSet, VecDeque};
use uuid::Uuid;

use crate::ascent::engine::reasoning::reasoning_graph::ReasoningGraph;

#[derive(Clone, Debug, PartialEq)]
pub struct PathResult {
    pub node_ids: Vec<Uuid>,
    pub action: f64,
}

pub struct Propagator<'a> {
    graph: &'a ReasoningGraph,
    tau: f64,
}

impl<'a> Propagator<'a> {
    pub fn new(graph: &'a ReasoningGraph, tau: f64) -> Self {
        Self { graph, tau }
    }

    pub fn with_default_tau(graph: &'a ReasoningGraph) -> Self {
        Self::new(graph, 1.0)
    }

    pub fn kernel(&self, source: Uuid, target: Uuid) -> f64 {
        if source == target {
            return 1.0;
        }
        if !self.is_reachable(source, target) {
            return 0.0;
        }
        self.sum_over_paths(source, target)
    }

    pub fn shortest_path(&self, source: Uuid, target: Uuid) -> Vec<Uuid> {
        if source == target {
            return vec![source];
        }

        let mut visited = HashSet::new();
        let mut queue: VecDeque<Vec<Uuid>> = VecDeque::new();
        queue.push_back(vec![source]);

        while let Some(path) = queue.pop_front() {
            let current = *path.last().unwrap();

            if current == target {
                return path;
            }

            if visited.contains(&current) {
                continue;
            }
            visited.insert(current);

            if let Some(node) = self.graph.get(&current) {
                for &child_id in &node.children {
                    if !visited.contains(&child_id) {
                        let mut new_path = path.clone();
                        new_path.push(child_id);
                        queue.push_back(new_path);
                    }
                }
            }
        }

        Vec::new()
    }

    pub fn path_action(&self, node_ids: &[Uuid]) -> f64 {
        let mut total = 0.0;
        for nid in node_ids {
            if let Some(node) = self.graph.get(nid) {
                let l1 = node.l1_obstruction;
                if !l1.is_nan() {
                    total += l1;
                }
            }
        }
        total
    }

    pub fn amplitude(&self, source: Uuid, target: Uuid) -> f64 {
        if source == target {
            return 1.0;
        }
        let path = self.shortest_path(source, target);
        if path.is_empty() {
            return 0.0;
        }
        let action = self.path_action(&path);
        (-action * self.tau).exp()
    }

    pub fn all_paths(&self, source: Uuid, target: Uuid, max_depth: usize) -> Vec<PathResult> {
        if source == target {
            return vec![PathResult {
                node_ids: vec![source],
                action: 0.0,
            }];
        }

        let mut results = Vec::new();
        let mut visited = HashSet::new();
        let mut path = vec![source];
        self.dfs_paths(
            source,
            target,
            &mut visited,
            &mut path,
            &mut results,
            max_depth,
        );
        results
    }

    fn dfs_paths(
        &self,
        current: Uuid,
        target: Uuid,
        visited: &mut HashSet<Uuid>,
        path: &mut Vec<Uuid>,
        results: &mut Vec<PathResult>,
        max_depth: usize,
    ) {
        if path.len() > max_depth {
            return;
        }
        if current == target {
            results.push(PathResult {
                node_ids: path.clone(),
                action: self.path_action(path),
            });
            return;
        }

        visited.insert(current);
        if let Some(node) = self.graph.get(&current) {
            let children: Vec<Uuid> = node.children.clone();
            for child_id in children {
                if !visited.contains(&child_id) {
                    path.push(child_id);
                    self.dfs_paths(child_id, target, visited, path, results, max_depth);
                    path.pop();
                }
            }
        }
        visited.remove(&current);
    }

    pub fn sum_over_paths(&self, source: Uuid, target: Uuid) -> f64 {
        let paths = self.all_paths(source, target, 50);
        if paths.is_empty() {
            return 0.0;
        }
        paths.iter().map(|p| (-p.action * self.tau).exp()).sum()
    }

    fn is_reachable(&self, source: Uuid, target: Uuid) -> bool {
        let mut visited = HashSet::new();
        let mut queue = VecDeque::new();
        queue.push_back(source);

        while let Some(current) = queue.pop_front() {
            if current == target {
                return true;
            }
            if visited.contains(&current) {
                continue;
            }
            visited.insert(current);
            if let Some(node) = self.graph.get(&current) {
                for &child_id in &node.children {
                    queue.push_back(child_id);
                }
            }
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::engine::reasoning::reasoning_graph::{NodeType, ReasoningNode};

    fn make_node(l1: f64) -> ReasoningNode {
        ReasoningNode {
            id: Uuid::new_v4(),
            content: "test".to_string(),
            node_type: NodeType::Prompt,
            parents: Vec::new(),
            children: Vec::new(),
            l1_obstruction: l1,
            failures: Vec::new(),
            metadata: std::collections::HashMap::new(),
        }
    }

    fn chain_graph(n: usize, l1: f64) -> (ReasoningGraph, Vec<Uuid>) {
        let mut g = ReasoningGraph::new();
        let mut ids = Vec::new();
        for _ in 0..n {
            let node = make_node(l1);
            let id = g.insert(node);
            ids.push(id);
        }
        for i in 0..n - 1 {
            g.connect(ids[i], ids[i + 1]);
        }
        (g, ids)
    }

    #[test]
    fn test_self_propagation() {
        let (g, ids) = chain_graph(3, 0.1);
        let prop = Propagator::with_default_tau(&g);
        assert_eq!(prop.kernel(ids[0], ids[0]), 1.0);
    }

    #[test]
    fn test_disconnected_nodes() {
        let mut g = ReasoningGraph::new();
        let a = g.insert(make_node(0.0));
        let b = g.insert(make_node(0.0));
        let prop = Propagator::with_default_tau(&g);
        assert_eq!(prop.kernel(a, b), 0.0);
    }

    #[test]
    fn test_chain_shortest_path() {
        let (g, ids) = chain_graph(3, 0.1);
        let prop = Propagator::with_default_tau(&g);
        let path = prop.shortest_path(ids[0], ids[2]);
        assert_eq!(path.len(), 3);
    }

    #[test]
    fn test_chain_amplitude() {
        let (g, ids) = chain_graph(3, 0.1);
        let prop = Propagator::with_default_tau(&g);
        let amp = prop.amplitude(ids[0], ids[2]);
        let expected = (-0.3_f64).exp();
        assert!((amp - expected).abs() < 1e-10);
    }

    #[test]
    fn test_diamond_two_paths() {
        let mut g = ReasoningGraph::new();
        let a = g.insert(make_node(0.1));
        let b = g.insert(make_node(0.2));
        let c = g.insert(make_node(0.3));
        let d = g.insert(make_node(0.1));
        g.connect(a, b);
        g.connect(a, c);
        g.connect(b, d);
        g.connect(c, d);

        let prop = Propagator::with_default_tau(&g);
        let paths = prop.all_paths(a, d, 50);
        assert_eq!(paths.len(), 2);
    }

    #[test]
    fn test_diamond_sum_over_paths() {
        let mut g = ReasoningGraph::new();
        let a = g.insert(make_node(0.1));
        let b = g.insert(make_node(0.2));
        let c = g.insert(make_node(0.3));
        let d = g.insert(make_node(0.1));
        g.connect(a, b);
        g.connect(a, c);
        g.connect(b, d);
        g.connect(c, d);

        let prop = Propagator::with_default_tau(&g);
        let total = prop.sum_over_paths(a, d);
        let expected = (-0.4_f64).exp() + (-0.5_f64).exp();
        assert!((total - expected).abs() < 1e-10);
    }

    #[test]
    fn test_tau_zero_gives_path_count() {
        let mut g = ReasoningGraph::new();
        let a = g.insert(make_node(0.1));
        let b = g.insert(make_node(0.2));
        let c = g.insert(make_node(0.3));
        let d = g.insert(make_node(0.1));
        g.connect(a, b);
        g.connect(a, c);
        g.connect(b, d);
        g.connect(c, d);

        let prop = Propagator::new(&g, 0.0);
        let total = prop.sum_over_paths(a, d);
        assert!((total - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_reverse_direction_disconnected() {
        let mut g = ReasoningGraph::new();
        let a = g.insert(make_node(0.0));
        let b = g.insert(make_node(0.0));
        g.connect(a, b);

        let prop = Propagator::with_default_tau(&g);
        assert_eq!(prop.kernel(b, a), 0.0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__propagator.rs
