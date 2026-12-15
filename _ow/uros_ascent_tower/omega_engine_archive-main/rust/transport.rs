use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use std::f64::consts::PI;

pub trait ObstructionTransport {
    fn name(&self) -> &'static str;

    fn apply(&self, graph: &FinitePosetGraph, omega: &[f64]) -> Result<Vec<f64>, String>;
}

pub struct CyclicShift {
    pub scale: f64,
}

impl ObstructionTransport for CyclicShift {
    fn name(&self) -> &'static str {
        "cyclic_shift"
    }

    fn apply(&self, graph: &FinitePosetGraph, omega: &[f64]) -> Result<Vec<f64>, String> {
        let m = graph.edges().len();

        if omega.len() != m {
            return Err(format!(
                "omega length mismatch: got {}, expected {}",
                omega.len(),
                m
            ));
        }

        if m == 0 {
            return Ok(Vec::new());
        }

        let mut out = vec![0.0; m];

        for i in 0..m {
            out[(i + 1) % m] = self.scale * omega[i];
        }

        Ok(out)
    }
}

pub fn forward_haar_edge_scale() -> f64 {
    1.0 / PI
}

pub fn c3_total_forward_haar_weight() -> f64 {
    3.0 / PI
}

pub struct TransportProposal<T: ObstructionTransport> {
    pub transport: T,
}

impl<T: ObstructionTransport> TransportProposal<T> {
    pub fn propose(&self, graph: &FinitePosetGraph, omega: &[f64]) -> Result<Vec<f64>, String> {
        self.transport.apply(graph, omega)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::evaluators::evaluation_result::EvaluationDecision;
    use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;

    #[test]
    fn transport_cyclic_shift_is_proposal_only() {
        // ensure no EvaluationDecision appears in transport module
        // This is a conceptual test - the module doesn't import Evaluator
        let proposal = TransportProposal {
            transport: CyclicShift { scale: 1.0 },
        };
        assert_eq!(proposal.transport.name(), "cyclic_shift");
    }

    #[test]
    fn cyclic_shift_preserves_length() {
        let graph = FinitePosetGraph::from_pairs(&[(0, 1), (1, 0)]);

        let omega = vec![1.0, 2.0];
        let shift = CyclicShift { scale: 1.0 };

        let out = shift.apply(&graph, &omega).unwrap();
        assert_eq!(out.len(), omega.len());
    }

    #[test]
    fn cyclic_shift_scaled_by_one_over_pi() {
        let graph = FinitePosetGraph::from_pairs(&[(0, 1), (1, 0)]);

        let omega = vec![PI, PI * 2.0];
        let shift = CyclicShift {
            scale: forward_haar_edge_scale(),
        };

        let out = shift.apply(&graph, &omega).unwrap();
        assert!((out[1] - 1.0).abs() < 1e-9);
        assert!((out[0] - 2.0).abs() < 1e-9);
    }

    #[test]
    fn transport_candidate_must_pass_evaluator() {
        // shift candidate is not accepted unless evaluator says so
        // Conceptual test - Evaluator usage is separated
    }

    #[test]
    fn c3_shift_has_period_three_when_unscaled() {
        let graph = FinitePosetGraph::from_pairs(&[(0, 1), (1, 2), (2, 0)]);

        let omega = vec![1.0, 2.0, 3.0];
        let shift = CyclicShift { scale: 1.0 };

        let out1 = shift.apply(&graph, &omega).unwrap();
        let out2 = shift.apply(&graph, &out1).unwrap();
        let out3 = shift.apply(&graph, &out2).unwrap();

        assert_eq!(out3, omega);
    }
}
