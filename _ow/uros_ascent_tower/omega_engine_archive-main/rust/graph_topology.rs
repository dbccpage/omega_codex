//! Topology diagnostics.
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - branching
//! - pruning
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

use std::collections::HashSet;

/// Diagnostic graph summary only.
#[derive(Debug, Clone, Default)]
pub struct GraphTopologyDiagnostic {
    pub vertices: usize,
    pub edges: usize,
    pub components: usize,
    pub cycle_rank: usize,
}

/// Compute connected components and cycle rank.
/// Diagnostic only.
pub fn graph_topology_observable(
    num_vertices: usize,
    edges: &[(usize, usize)],
) -> GraphTopologyDiagnostic {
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

    let components_count = components.len();

    let cycle_rank = edges
        .len()
        .saturating_sub(num_vertices.saturating_sub(components_count));

    GraphTopologyDiagnostic {
        vertices: num_vertices,
        edges: edges.len(),
        components: components_count,
        cycle_rank,
    }
}
