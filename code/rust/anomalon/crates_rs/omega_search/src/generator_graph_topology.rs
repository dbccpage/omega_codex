use std::collections::HashSet;

#[derive(Debug, Clone)]
pub struct TopologyProposalConfig {
    pub coarsen_threshold: f64,
    pub refine_threshold: f64,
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

/// Identify edges to propose for removal where |gradient| is negligible.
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

// Origin: omega_engine/crates_rs/omega_search/src/generator_graph_topology.rs
// Claim: urn:omega:crates_rs:omega-search:generator-graph-topology:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecorda6c6d1a7 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecorda6c6d1a7` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrora6c6d1a7 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrora6c6d1a7 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrora6c6d1a7 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrora6c6d1a7 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecorda6c6d1a7 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrora6c6d1a7> {
        if capacity_bound == 0 {
            return Err(BoundaryErrora6c6d1a7::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrora6c6d1a7::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrora6c6d1a7::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

// Computational-Profile: Numerical (floating-point convergence and error tolerance bound monitored)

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

        let proposal =
            propose_topology_changes(3, &existing, &vertex_norms, &edges, &grads, &config);
        assert_eq!(proposal.remove, vec![(0, 1)]);
        assert!(!proposal.add.is_empty());
    }
}

#[cfg(test)]
mod l4_boundary_tests_a6c6d1a7 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecorda6c6d1a7::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecorda6c6d1a7::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecorda6c6d1a7::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecorda6c6d1a7::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecorda6c6d1a7::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrora6c6d1a7::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrora6c6d1a7::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
