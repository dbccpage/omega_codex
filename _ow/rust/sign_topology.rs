// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028_1__sign_topology.rs bytes=4363 sha256=9b535f8d1868022c064fe47ff3f821f0c1715253cf0ac64cb8a660efaaa06b75
//! Sign Topology Graph Module
//!
//! Evaluates gauge removability for signed graphs using Z2 cohomology.
//! If all cycles have a positive product of edge signs, the sign is a coboundary
//! and the graph is gauge-removable.

use std::collections::HashMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SignEdge {
    pub target: u32,
    pub sign: i32,
}

pub struct SignTopologyGraph {
    nodes: Vec<u32>,
    adj: HashMap<u32, Vec<SignEdge>>,
}

impl SignTopologyGraph {
    pub fn new(nodes: Vec<u32>, adj: HashMap<u32, Vec<SignEdge>>) -> Self {
        Self { nodes, adj }
    }

    /// Detect if the signed graph is gauge-removable (i.e. all cycles have positive sign product).
    /// This is equivalent to checking if the graph is bipartite when edges with sign=-1 are considered.
    pub fn detect_gauge_removable(&self) -> bool {
        let mut color: HashMap<u32, i32> = HashMap::new();

        for &node in &self.nodes {
            if !color.contains_key(&node) && !self.dfs(node, 1, &mut color) {
                return false;
            }
        }
        true
    }

    fn dfs(&self, node: u32, c: i32, color: &mut HashMap<u32, i32>) -> bool {
        color.insert(node, c);
        if let Some(edges) = self.adj.get(&node) {
            for edge in edges {
                let next_c = c * edge.sign;
                if let Some(&existing_c) = color.get(&edge.target) {
                    if existing_c != next_c {
                        return false;
                    }
                } else {
                    if !self.dfs(edge.target, next_c, color) {
                        return false;
                    }
                }
            }
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_adj(edges: &[(u32, u32, i32)]) -> HashMap<u32, Vec<SignEdge>> {
        let mut adj: HashMap<u32, Vec<SignEdge>> = HashMap::new();
        for &(u, v, s) in edges {
            adj.entry(u)
                .or_default()
                .push(SignEdge { target: v, sign: s });
            adj.entry(v)
                .or_default()
                .push(SignEdge { target: u, sign: s });
        }
        adj
    }

    #[test]
    fn test_all_positive_triangle_is_gauge_removable() {
        let nodes = vec![0u32, 1, 2];
        let adj = make_adj(&[(0, 1, 1), (1, 2, 1), (0, 2, 1)]);
        let g = SignTopologyGraph::new(nodes, adj);
        assert!(
            g.detect_gauge_removable(),
            "All-+1 triangle IS gauge-removable"
        );
    }

    #[test]
    fn test_all_negative_triangle_is_not_gauge_removable() {
        let nodes = vec![0u32, 1, 2];
        let adj = make_adj(&[(0, 1, -1), (1, 2, -1), (0, 2, -1)]);
        let g = SignTopologyGraph::new(nodes, adj);
        assert!(
            !g.detect_gauge_removable(),
            "All--1 triangle should NOT be gauge-removable"
        );
    }

    #[test]
    fn test_alternating_square_is_gauge_removable() {
        // 4-cycle with sign pattern +1,-1,+1,-1 — bipartite with the twist
        let nodes = vec![0u32, 1, 2, 3];
        let adj = make_adj(&[(0, 1, 1), (1, 2, -1), (2, 3, 1), (3, 0, -1)]);
        let g = SignTopologyGraph::new(nodes, adj);
        assert!(
            g.detect_gauge_removable(),
            "Alternating 4-cycle should be gauge-removable"
        );
    }

    #[test]
    fn test_single_node_graph() {
        let nodes = vec![0u32];
        let g = SignTopologyGraph::new(nodes, HashMap::new());
        assert!(
            g.detect_gauge_removable(),
            "Single node graph is trivially gauge-removable"
        );
    }

    #[test]
    fn test_two_nodes_positive_edge() {
        let nodes = vec![0u32, 1];
        let adj = make_adj(&[(0, 1, 1)]);
        let g = SignTopologyGraph::new(nodes, adj);
        // Single +1 edge: 2-colorable → gauge-removable
        assert!(g.detect_gauge_removable());
    }

    #[test]
    fn test_two_nodes_negative_edge() {
        let nodes = vec![0u32, 1];
        let adj = make_adj(&[(0, 1, -1)]);
        let g = SignTopologyGraph::new(nodes, adj);
        // Single -1 edge is also 2-colorable with the -1 twist
        assert!(g.detect_gauge_removable());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028_1__sign_topology.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__sign_topology.rs bytes=3720 sha256=859c9c8c9e026edd11df27fd5cf2a5bbdaf4fa7b9ad93f2737634836b0ab1fb0

use std::collections::HashMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SignEdge {
    pub target: u32,
    pub sign: i32,
}

pub struct SignTopologyGraph {
    nodes: Vec<u32>,
    adj: HashMap<u32, Vec<SignEdge>>,
}

impl SignTopologyGraph {
    pub fn new(nodes: Vec<u32>, adj: HashMap<u32, Vec<SignEdge>>) -> Self {
        Self { nodes, adj }
    }

    pub fn detect_gauge_removable(&self) -> bool {
        let mut color: HashMap<u32, i32> = HashMap::new();

        for &node in &self.nodes {
            if !color.contains_key(&node) && !self.dfs(node, 1, &mut color) {
                return false;
            }
        }
        true
    }

    fn dfs(&self, node: u32, c: i32, color: &mut HashMap<u32, i32>) -> bool {
        color.insert(node, c);
        if let Some(edges) = self.adj.get(&node) {
            for edge in edges {
                let next_c = c * edge.sign;
                if let Some(&existing_c) = color.get(&edge.target) {
                    if existing_c != next_c {
                        return false;
                    }
                } else {
                    if !self.dfs(edge.target, next_c, color) {
                        return false;
                    }
                }
            }
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_adj(edges: &[(u32, u32, i32)]) -> HashMap<u32, Vec<SignEdge>> {
        let mut adj: HashMap<u32, Vec<SignEdge>> = HashMap::new();
        for &(u, v, s) in edges {
            adj.entry(u)
                .or_default()
                .push(SignEdge { target: v, sign: s });
            adj.entry(v)
                .or_default()
                .push(SignEdge { target: u, sign: s });
        }
        adj
    }

    #[test]
    fn test_all_positive_triangle_is_gauge_removable() {
        let nodes = vec![0u32, 1, 2];
        let adj = make_adj(&[(0, 1, 1), (1, 2, 1), (0, 2, 1)]);
        let g = SignTopologyGraph::new(nodes, adj);
        assert!(
            g.detect_gauge_removable(),
            "All-+1 triangle IS gauge-removable"
        );
    }

    #[test]
    fn test_all_negative_triangle_is_not_gauge_removable() {
        let nodes = vec![0u32, 1, 2];
        let adj = make_adj(&[(0, 1, -1), (1, 2, -1), (0, 2, -1)]);
        let g = SignTopologyGraph::new(nodes, adj);
        assert!(
            !g.detect_gauge_removable(),
            "All--1 triangle should NOT be gauge-removable"
        );
    }

    #[test]
    fn test_alternating_square_is_gauge_removable() {
        let nodes = vec![0u32, 1, 2, 3];
        let adj = make_adj(&[(0, 1, 1), (1, 2, -1), (2, 3, 1), (3, 0, -1)]);
        let g = SignTopologyGraph::new(nodes, adj);
        assert!(
            g.detect_gauge_removable(),
            "Alternating 4-cycle should be gauge-removable"
        );
    }

    #[test]
    fn test_single_node_graph() {
        let nodes = vec![0u32];
        let g = SignTopologyGraph::new(nodes, HashMap::new());
        assert!(
            g.detect_gauge_removable(),
            "Single node graph is trivially gauge-removable"
        );
    }

    #[test]
    fn test_two_nodes_positive_edge() {
        let nodes = vec![0u32, 1];
        let adj = make_adj(&[(0, 1, 1)]);
        let g = SignTopologyGraph::new(nodes, adj);
        assert!(g.detect_gauge_removable());
    }

    #[test]
    fn test_two_nodes_negative_edge() {
        let nodes = vec![0u32, 1];
        let adj = make_adj(&[(0, 1, -1)]);
        let g = SignTopologyGraph::new(nodes, adj);
        assert!(g.detect_gauge_removable());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__sign_topology.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__sign_topology.rs bytes=286 sha256=4f657da1d300d3d34504aef87e2525524d7aa3496811c0a726fc8f3f98a7280f
use std::collections::HashMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SignEdge {
    pub target: u32,
    pub sign: i32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignTopologyGraph {
    nodes: Vec<u32>,
    adj: HashMap<u32, Vec<SignEdge>>,
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__sign_topology.rs
