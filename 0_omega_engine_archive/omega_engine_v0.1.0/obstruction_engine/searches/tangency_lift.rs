// ═══════════════════════════════════════════════════════════════════
// Tangency Lift Search
// ═══════════════════════════════════════════════════════════════════
//
// Locality-restricted candidate generation using tangency constraints.
//
// Design principle:
//   Do NOT constrain many arbitrary points.
//   Constrain one critical obstruction locus to higher order.
//
//   critical edge e
//     → local divisor D_e
//     → order-k tangency constraint
//     → candidate lift P'
//
// This aligns with the autopoietic rule:
//   h₁ ≠ 0 and local descent exhausted
//     → add structure at support(h₁)
//
// Generators ONLY propose. They do NOT:
//   - Accept or reject
//   - Score or rank
//   - Compute Φ₁ or Ξ
//   - Make descent decisions
//
// Acceptance is exclusively in DescentEvaluator.

use crate::obstruction_engine::algebra::homological::critical_graph::CriticalGraph;

/// A tangency constraint anchored at a critical edge.
///
/// Encodes: "impose order-k local structure at this obstruction locus."
#[derive(Debug, Clone, PartialEq)]
pub struct TangencyLiftConstraint {
    /// The critical edge where h₁ concentrates.
    pub anchor_edge: usize,
    /// The tangency order: higher = stronger local constraint.
    pub order: usize,
}

/// A tangency lift candidate: a constraint ready for graph rewriting.
///
/// This is a proposal, not an accepted step.
/// The evaluator decides acceptance via Φ₁ and Ξ only.
#[derive(Debug, Clone)]
pub struct TangencyLiftCandidate {
    /// The tangency constraint that generated this candidate.
    pub constraint: TangencyLiftConstraint,
    /// The proposed modified 1-cochain (if computed).
    pub proposed_tau: Option<Vec<f64>>,
}

/// Propose tangency lift constraints at every primal support edge,
/// for orders 1 through max_order.
///
/// Does not score, rank, accept, or evaluate.
pub fn propose_tangency_lifts(
    critical_graph: &CriticalGraph,
    max_order: usize,
) -> Vec<TangencyLiftConstraint> {
    let mut proposals = Vec::new();
    for &edge in &critical_graph.primal_support_edges {
        for order in 1..=max_order {
            proposals.push(TangencyLiftConstraint {
                anchor_edge: edge,
                order,
            });
        }
    }
    proposals
}

// ═══════════════════════════════════════════════════════════════════
// Tests
// ═══════════════════════════════════════════════════════════════════

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_critical_graph() -> CriticalGraph {
        CriticalGraph {
            primal_support_edges: vec![2, 5],
            dual_saturated_edges: vec![2],
        }
    }

    #[test]
    fn proposes_correct_count() {
        let cg = sample_critical_graph();
        let proposals = propose_tangency_lifts(&cg, 3);
        // 2 edges × 3 orders = 6 proposals
        assert_eq!(proposals.len(), 6);
    }

    #[test]
    fn proposals_cover_all_edges_and_orders() {
        let cg = sample_critical_graph();
        let proposals = propose_tangency_lifts(&cg, 2);
        assert!(proposals.contains(&TangencyLiftConstraint {
            anchor_edge: 2,
            order: 1
        }));
        assert!(proposals.contains(&TangencyLiftConstraint {
            anchor_edge: 2,
            order: 2
        }));
        assert!(proposals.contains(&TangencyLiftConstraint {
            anchor_edge: 5,
            order: 1
        }));
        assert!(proposals.contains(&TangencyLiftConstraint {
            anchor_edge: 5,
            order: 2
        }));
    }

    #[test]
    fn empty_critical_graph_yields_no_proposals() {
        let cg = CriticalGraph {
            primal_support_edges: vec![],
            dual_saturated_edges: vec![],
        };
        assert!(propose_tangency_lifts(&cg, 5).is_empty());
    }

    #[test]
    fn order_zero_yields_no_proposals() {
        let cg = sample_critical_graph();
        assert!(propose_tangency_lifts(&cg, 0).is_empty());
    }
}
