// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__cohomology.rs bytes=7211 sha256=d69a26e6640178ace6fd3251f739201c6b0de6ab9840e8ab67a57ffb67243716
//! --- yaml
//! title: cohomology
//! file_name: cohomology.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l097/sbe/cohomology.rs
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Cech Cohomology and Graph Homology
//! substrate: Rust
//! version: 1
//! ---
//!
//! # SBE Cohomology Module
//!
//! Provides topological invariants for reasoning trajectories:
//! - Cech cohomology for covering analysis
//! - Graph homology for cycle detection
//! - Directed cycle analysis for reasoning loops
//! - Reasoning topology classification

use std::collections::HashSet;

/// Cech cohomology computation for open covers.
///
/// Given a cover {U_i} of a space X, computes H^k(X; R) via the Cech complex.
#[derive(Debug, Clone, Default)]
pub struct CechCohomology {
    /// Betti numbers: dim H^k
    pub betti: Vec<usize>,
    /// Euler characteristic: sum (-1)^k * betti_k
    pub euler_char: i64,
    /// First Betti number (H^1 dimension) - cycles/hallucinations
    pub betti_1: usize,
    /// Whether the sequence is exact (no obstructions)
    pub exact: bool,
}

impl CechCohomology {
    /// Create a new Cech cohomology computation result.
    pub fn new(betti: Vec<usize>) -> Self {
        let euler_char = betti
            .iter()
            .enumerate()
            .map(|(k, &b)| if k % 2 == 0 { b as i64 } else { -(b as i64) })
            .sum();
        let betti_1 = betti.get(1).copied().unwrap_or(0);
        let exact = betti_1 == 0;
        Self {
            betti,
            euler_char,
            betti_1,
            exact,
        }
    }

    /// Compute Cech cohomology from a simplicial complex given by maximal simplices.
    pub fn from_simplices(_simplices: &[Vec<usize>]) -> Self {
        // Stub: returns trivial cohomology
        Self::new(vec![1])
    }

    /// Compute Cech cohomology from a graph (num_vertices, edges).
    ///
    /// Uses graph homology to compute Betti numbers:
    /// - betti_0 = number of connected components
    /// - betti_1 = number of independent cycles = |E| - |V| + c
    pub fn compute(num_vertices: usize, edges: &[(usize, usize)]) -> Self {
        let homology = GraphHomology::from_edges(num_vertices, edges);
        Self::new(vec![homology.components, homology.cycles])
    }
}

/// Graph homology computation.
///
/// For a graph G = (V, E), computes:
/// - H_0: connected components
/// - H_1: independent cycles (first Betti number = |E| - |V| + c)
#[derive(Debug, Clone, Default)]
pub struct GraphHomology {
    /// Number of vertices
    pub vertices: usize,
    /// Number of edges
    pub edges: usize,
    /// Number of connected components (H_0)
    pub components: usize,
    /// First Betti number: independent cycles (H_1)
    pub cycles: usize,
}

impl GraphHomology {
    /// Create a new graph homology result.
    pub fn new(vertices: usize, edges: usize, components: usize) -> Self {
        // H_1 = |E| - |V| + c (Euler formula for graphs)
        let cycles = edges.saturating_sub(vertices).saturating_add(components);
        Self {
            vertices,
            edges,
            components,
            cycles,
        }
    }

    /// Compute graph homology from an edge list.
    pub fn from_edges(num_vertices: usize, edges: &[(usize, usize)]) -> Self {
        // Simple union-find for component counting
        let mut parent: Vec<usize> = (0..num_vertices).collect();

        fn find(parent: &mut [usize], x: usize) -> usize {
            if parent[x] != x {
                parent[x] = find(parent, parent[x]);
            }
            parent[x]
        }

        for &(u, v) in edges {
            let pu = find(&mut parent, u);
            let pv = find(&mut parent, v);
            if pu != pv {
                parent[pu] = pv;
            }
        }

        let components: HashSet<usize> = (0..num_vertices).map(|i| find(&mut parent, i)).collect();

        Self::new(num_vertices, edges.len(), components.len())
    }
}

/// Directed cycle analysis for reasoning graphs.
///
/// Detects cycles in directed graphs representing reasoning flows.
#[derive(Debug, Clone, Default)]
pub struct DirectedCycleAnalysis {
    /// Whether the graph contains any cycles
    pub has_cycles: bool,
    /// Number of strongly connected components
    pub scc_count: usize,
    /// Nodes participating in cycles
    pub cyclic_nodes: Vec<usize>,
}

impl DirectedCycleAnalysis {
    /// Create a new directed cycle analysis result.
    pub fn new(has_cycles: bool, scc_count: usize, cyclic_nodes: Vec<usize>) -> Self {
        Self {
            has_cycles,
            scc_count,
            cyclic_nodes,
        }
    }

    /// Analyze a directed graph for cycles.
    pub fn analyze(_num_vertices: usize, _edges: &[(usize, usize)]) -> Self {
        // Stub: assumes acyclic
        Self::new(false, 0, vec![])
    }
}

/// Reasoning topology classification.
///
/// Classifies the topological structure of a reasoning trajectory.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReasoningTopology {
    /// Linear chain: no branching or merging
    Linear,
    /// Tree: branching but no merging (DAG with unique paths)
    Tree,
    /// DAG: directed acyclic graph with merging
    Dag,
    /// Cyclic: contains reasoning loops
    Cyclic,
    /// Disconnected: multiple independent components
    Disconnected,
}

impl ReasoningTopology {
    /// Classify the topology from graph structure.
    pub fn classify(homology: &GraphHomology, cycle_analysis: &DirectedCycleAnalysis) -> Self {
        if homology.components > 1 {
            ReasoningTopology::Disconnected
        } else if cycle_analysis.has_cycles {
            ReasoningTopology::Cyclic
        } else if homology.cycles > 0 {
            ReasoningTopology::Dag
        } else if homology.edges + 1 == homology.vertices {
            ReasoningTopology::Tree
        } else {
            ReasoningTopology::Linear
        }
    }
}

impl Default for ReasoningTopology {
    fn default() -> Self {
        ReasoningTopology::Linear
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_graph_homology_tree() {
        // Tree: 4 vertices, 3 edges, 1 component -> 0 cycles
        let h = GraphHomology::from_edges(4, &[(0, 1), (1, 2), (1, 3)]);
        assert_eq!(h.components, 1);
        assert_eq!(h.cycles, 0);
    }

    #[test]
    fn test_graph_homology_cycle() {
        // Triangle: 3 vertices, 3 edges, 1 component -> 1 cycle
        let h = GraphHomology::from_edges(3, &[(0, 1), (1, 2), (2, 0)]);
        assert_eq!(h.components, 1);
        assert_eq!(h.cycles, 1);
    }

    #[test]
    fn test_cech_euler_char() {
        // Point: H^0 = Z, betti = [1], euler = 1
        let c = CechCohomology::new(vec![1]);
        assert_eq!(c.euler_char, 1);

        // Circle: H^0 = Z, H^1 = Z, betti = [1, 1], euler = 0
        let c = CechCohomology::new(vec![1, 1]);
        assert_eq!(c.euler_char, 0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__cohomology.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__cohomology.rs bytes=4218 sha256=13d058a38d0fa38683b373bdc5367a07732997180ccc006508ea8bc75b52069a

use std::collections::HashSet;

#[derive(Debug, Clone, Default)]
pub struct CechCohomology {
    pub betti: Vec<usize>,
    pub euler_char: i64,
    pub betti_1: usize,
    pub exact: bool,
}

impl CechCohomology {
    pub fn new(betti: Vec<usize>) -> Self {
        let euler_char = betti
            .iter()
            .enumerate()
            .map(|(k, &b)| if k % 2 == 0 { b as i64 } else { -(b as i64) })
            .sum();
        let betti_1 = betti.get(1).copied().unwrap_or(0);
        let exact = betti_1 == 0;
        Self {
            betti,
            euler_char,
            betti_1,
            exact,
        }
    }

    pub fn from_simplices(_simplices: &[Vec<usize>]) -> Self {
        Self::new(vec![1])
    }

    pub fn compute(num_vertices: usize, edges: &[(usize, usize)]) -> Self {
        let homology = GraphHomology::from_edges(num_vertices, edges);
        Self::new(vec![homology.components, homology.cycles])
    }
}

#[derive(Debug, Clone, Default)]
pub struct GraphHomology {
    pub vertices: usize,
    pub edges: usize,
    pub components: usize,
    pub cycles: usize,
}

impl GraphHomology {
    pub fn new(vertices: usize, edges: usize, components: usize) -> Self {
        let cycles = edges.saturating_sub(vertices).saturating_add(components);
        Self {
            vertices,
            edges,
            components,
            cycles,
        }
    }

    pub fn from_edges(num_vertices: usize, edges: &[(usize, usize)]) -> Self {
        let mut parent: Vec<usize> = (0..num_vertices).collect();

        fn find(parent: &mut [usize], x: usize) -> usize {
            if parent[x] != x {
                parent[x] = find(parent, parent[x]);
            }
            parent[x]
        }

        for &(u, v) in edges {
            let pu = find(&mut parent, u);
            let pv = find(&mut parent, v);
            if pu != pv {
                parent[pu] = pv;
            }
        }

        let components: HashSet<usize> = (0..num_vertices).map(|i| find(&mut parent, i)).collect();

        Self::new(num_vertices, edges.len(), components.len())
    }
}

#[derive(Debug, Clone, Default)]
pub struct DirectedCycleAnalysis {
    pub has_cycles: bool,
    pub scc_count: usize,
    pub cyclic_nodes: Vec<usize>,
}

impl DirectedCycleAnalysis {
    pub fn new(has_cycles: bool, scc_count: usize, cyclic_nodes: Vec<usize>) -> Self {
        Self {
            has_cycles,
            scc_count,
            cyclic_nodes,
        }
    }

    pub fn analyze(_num_vertices: usize, _edges: &[(usize, usize)]) -> Self {
        Self::new(false, 0, vec![])
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReasoningTopology {
    Linear,
    Tree,
    Dag,
    Cyclic,
    Disconnected,
}

impl ReasoningTopology {
    pub fn classify(homology: &GraphHomology, cycle_analysis: &DirectedCycleAnalysis) -> Self {
        if homology.components > 1 {
            ReasoningTopology::Disconnected
        } else if cycle_analysis.has_cycles {
            ReasoningTopology::Cyclic
        } else if homology.cycles > 0 {
            ReasoningTopology::Dag
        } else if homology.edges + 1 == homology.vertices {
            ReasoningTopology::Tree
        } else {
            ReasoningTopology::Linear
        }
    }
}

impl Default for ReasoningTopology {
    fn default() -> Self {
        ReasoningTopology::Linear
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_graph_homology_tree() {
        let h = GraphHomology::from_edges(4, &[(0, 1), (1, 2), (1, 3)]);
        assert_eq!(h.components, 1);
        assert_eq!(h.cycles, 0);
    }

    #[test]
    fn test_graph_homology_cycle() {
        let h = GraphHomology::from_edges(3, &[(0, 1), (1, 2), (2, 0)]);
        assert_eq!(h.components, 1);
        assert_eq!(h.cycles, 1);
    }

    #[test]
    fn test_cech_euler_char() {
        let c = CechCohomology::new(vec![1]);
        assert_eq!(c.euler_char, 1);

        let c = CechCohomology::new(vec![1, 1]);
        assert_eq!(c.euler_char, 0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__cohomology.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__homological__cohomology.rs bytes=29 sha256=e16eb29b7726f45eca01e1c91f91d0b2d7db7982c04a528941c104fea4a3b3df
// Stub file: cohomology.rs
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__homological__cohomology.rs
