// ═══════════════════════════════════════════════════════════════════
// Critical Graph Lift Generator
// ═══════════════════════════════════════════════════════════════════
//
// Locality-restricted candidate generation from a CriticalGraph.
//
// Generators propose local lifts near the critical graph:
//   - EdgeSplit: split an edge where h₁ concentrates
//   - SaturationHub: propose a hub vertex at a dual-saturated locus
//
// Generators ONLY propose. They do NOT:
//   - Accept or reject
//   - Score or rank
//   - Compute Φ₁ or Ξ
//   - Make descent decisions
//
// Acceptance is exclusively in DescentEvaluator.

use crate::obstruction_engine::algebra::homological::critical_graph::CriticalGraph;

#[derive(Debug, Clone, PartialEq)]
pub enum LiftProposal {
    EdgeSplit { edge_index: usize },
    SaturationHub { anchor_edges: Vec<usize> },
    TangencyLift { anchor_edge: usize, order: usize },
}

pub fn propose_edge_splits(critical_graph: &CriticalGraph) -> Vec<LiftProposal> {
    critical_graph
        .primal_support_edges
        .iter()
        .map(|&edge_index| LiftProposal::EdgeSplit { edge_index })
        .collect()
}

pub fn propose_saturation_hubs(critical_graph: &CriticalGraph) -> Vec<LiftProposal> {
    if critical_graph.dual_saturated_edges.is_empty() {
        return Vec::new();
    }
    critical_graph
        .dual_saturated_edges
        .iter()
        .map(|&edge_index| LiftProposal::SaturationHub {
            anchor_edges: vec![edge_index],
        })
        .collect()
}

pub fn propose_cycle_hubs(critical_graph: &CriticalGraph) -> Vec<LiftProposal> {
    propose_saturation_hubs(critical_graph)
}

// ═══════════════════════════════════════════════════════════════════
// Tests
// ═══════════════════════════════════════════════════════════════════

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_critical_graph() -> CriticalGraph {
        CriticalGraph {
            primal_support_edges: vec![1, 3, 7],
            dual_saturated_edges: vec![1, 7],
        }
    }

    #[test]
    fn edge_splits_match_primal_support() {
        let cg = sample_critical_graph();
        let proposals = propose_edge_splits(&cg);
        assert_eq!(proposals.len(), 3);
        assert_eq!(proposals[0], LiftProposal::EdgeSplit { edge_index: 1 });
        assert_eq!(proposals[1], LiftProposal::EdgeSplit { edge_index: 3 });
        assert_eq!(proposals[2], LiftProposal::EdgeSplit { edge_index: 7 });
    }

    #[test]
    fn saturation_hubs_match_dual_saturated() {
        let cg = sample_critical_graph();
        let proposals = propose_saturation_hubs(&cg);
        assert_eq!(proposals.len(), 2);
        assert_eq!(
            proposals[0],
            LiftProposal::SaturationHub {
                anchor_edges: vec![1]
            }
        );
        assert_eq!(
            proposals[1],
            LiftProposal::SaturationHub {
                anchor_edges: vec![7]
            }
        );
    }

    #[test]
    fn empty_critical_graph_yields_no_proposals() {
        let cg = CriticalGraph {
            primal_support_edges: vec![],
            dual_saturated_edges: vec![],
        };
        assert!(propose_edge_splits(&cg).is_empty());
        assert!(propose_saturation_hubs(&cg).is_empty());
    }
}
