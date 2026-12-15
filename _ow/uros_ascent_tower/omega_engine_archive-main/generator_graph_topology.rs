//! Graph Topology Proposal Generator.
//!
//! Proposes topology changes (edge additions and removals) based on
//! flow diagnostics. Does NOT decide whether proposals are accepted —
//! that is the responsibility of the validation and engine layers.
//!
//! ## Proposal Strategy
//!
//! - **Refinement**: Propose adding edges between vertices with high
//!   gradient norms (strong causal influence regions).
//! - **Coarsening**: Propose removing edges where |∇α| is negligible
//!   (weak causal influence).
//!
//! This is a GENERATOR. It proposes candidates. It does not validate,
//! accept, reject, or orchestrate.

use std::collections::HashSet;

/// Configuration for topology proposal generation.
#[derive(Debug, Clone)]
pub struct TopologyProposalConfig {
    /// Threshold below which edges are proposed for removal (coarsening).
    pub coarsen_threshold: f64,
    /// Threshold above which vertex pairs are proposed for connection (refinement).
    pub refine_threshold: f64,
    /// Maximum number of edge additions to propose per step (budget).
    pub max_proposals: usize,
}

impl Default for TopologyProposalConfig {
    fn default() -> Self {
        Self {
            coarsen_threshold: 1e-4,
            refine_threshold: 0.5,
            max_proposals: 10,
        }
    }
}

/// A set of proposed topology changes. No decisions have been made.
#[derive(Debug, Clone)]
pub struct TopologyProposal {
    /// Edges proposed for addition (high-gradient regions).
    pub add: Vec<(usize, usize)>,
    /// Edges proposed for removal (low-gradient regions).
    pub remove: Vec<(usize, usize)>,
}

/// Propose topology changes based on flow diagnostics.
///
/// Combines refinement (add edges in high-gradient regions) and
/// coarsening (remove edges in low-gradient regions) into a single
/// proposal set. The caller decides what to accept.
pub fn propose_topology_changes(
    n_vertices: usize,
    existing_edges: &HashSet<(usize, usize)>,
    vertex_norms: &[f64],
    edges: &[(usize, usize)],
    edge_gradients: &[f64],
    config: &TopologyProposalConfig,
) -> TopologyProposal {
    let add = propose_refinement_edges(
        n_vertices,
        existing_edges,
        vertex_norms,
        config.refine_threshold,
        config.max_proposals,
    );
    let remove = propose_coarsening_edges(edges, edge_gradients, config.coarsen_threshold);
    TopologyProposal { add, remove }
}

/// Propose edges to add (refinement) in high-gradient regions.
///
/// For each pair (u, v) where both vertices have high gradient norms
/// and the edge doesn't already exist, propose adding it. Returns
/// at most `max_proposals` candidates sorted by descending score.
fn propose_refinement_edges(
    n_vertices: usize,
    existing_edges: &HashSet<(usize, usize)>,
    vertex_norms: &[f64],
    refine_threshold: f64,
    max_proposals: usize,
) -> Vec<(usize, usize)> {
    let mut candidates: Vec<(f64, usize, usize)> = Vec::new();

    for u in 0..n_vertices {
        if vertex_norms[u] < refine_threshold {
            continue;
        }
        for v in 0..n_vertices {
            if u == v {
                continue;
            }
            if existing_edges.contains(&(u, v)) {
                continue;
            }
            if vertex_norms[v] < refine_threshold {
                continue;
            }
            let score = vertex_norms[u] + vertex_norms[v];
            candidates.push((score, u, v));
        }
    }

    // Sort by descending score, take top max_proposals.
    candidates.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap_or(std::cmp::Ordering::Equal));
    candidates
        .into_iter()
        .take(max_proposals)
        .map(|(_, u, v)| (u, v))
        .collect()
}

/// Identify edges to propose for removal where |∇α| is negligible.
fn propose_coarsening_edges(
    edges: &[(usize, usize)],
    edge_gradients: &[f64],
    coarsen_threshold: f64,
) -> Vec<(usize, usize)> {
    edges
        .iter()
        .zip(edge_gradients.iter())
        .filter(|(_, &g)| g.abs() < coarsen_threshold)
        .map(|(&e, _)| e)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn edge_coarsening_removes_flat_edges() {
        let edges = vec![(0, 1), (1, 2)];
        let grads = vec![0.0001, 5.0]; // first edge is flat
        let to_remove = propose_coarsening_edges(&edges, &grads, 0.001);
        assert_eq!(to_remove, vec![(0, 1)]);
    }

    #[test]
    fn edge_refinement_proposes_in_high_gradient_regions() {
        let existing: HashSet<(usize, usize)> = [(0, 1)].into_iter().collect();
        let vertex_norms = vec![1.0, 1.0, 0.01]; // vertices 0,1 are high

        let proposals = propose_refinement_edges(3, &existing, &vertex_norms, 0.5, 10);
        // Should propose (1, 0) since both have high norms and (0,1) exists but (1,0) doesn't
        assert!(
            proposals.iter().any(|&(u, v)| u == 1 && v == 0),
            "Should propose edges between high-gradient vertices"
        );
        // Should NOT propose edges involving vertex 2 (low gradient)
        assert!(
            !proposals.iter().any(|&(u, v)| u == 2 || v == 2),
            "Should NOT propose edges involving low-gradient vertices"
        );
    }

    #[test]
    fn full_proposal_combines_refinement_and_coarsening() {
        let existing: HashSet<(usize, usize)> = [(0, 1), (1, 2)].into_iter().collect();
        let vertex_norms = vec![1.0, 1.0, 0.01];
        let edges = vec![(0, 1), (1, 2)];
        let grads = vec![0.0001, 5.0];

        let config = TopologyProposalConfig {
            coarsen_threshold: 0.001,
            refine_threshold: 0.5,
            max_proposals: 10,
        };

        let proposal = propose_topology_changes(3, &existing, &vertex_norms, &edges, &grads, &config);
        assert_eq!(proposal.remove, vec![(0, 1)]);
        assert!(!proposal.add.is_empty());
    }
}
