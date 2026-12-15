use crate::obstruction_engine::meta::meta_01::obstruction_from_graph_and_section;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use crate::obstruction_engine::types::Section;

use super::candidate_evaluation::evaluate_candidate;
use super::evaluation_result::{EvaluationDecision, EvaluationResult};
use super::observer_spec::ObserverSpec;

/// The evaluator. This is the ONLY gateway for acceptance decisions.
///
/// Pipeline:
///   (graph, section) -> obstruction -> Phi1, Gamma2, R_cl, Xi -> Accept/Reject
pub struct Evaluator;

impl Evaluator {
    /// Evaluate a candidate transition:
    ///   (graph_before, section_before) → (graph_after, section_after)
    ///
    /// Constructs obstructions internally. Density matrices and observables
    /// are no longer external inputs but are derived formally in the evaluation itself.
    /// Returns the full evaluation trace.
    pub fn evaluate(
        graph_before: &FinitePosetGraph,
        section_before: &Section,
        graph_after: &FinitePosetGraph,
        section_after: &Section,
        observer: &ObserverSpec,
    ) -> Result<EvaluationResult, String> {
        let obs_before = obstruction_from_graph_and_section(graph_before, section_before)
            .map_err(|e| format!("before obstruction error: {}", e))?;
        let obs_after = obstruction_from_graph_and_section(graph_after, section_after)
            .map_err(|e| format!("after obstruction error: {}", e))?;

        evaluate_candidate(&obs_before, &obs_after, graph_before, graph_after, observer)
    }

    /// Convenience: return bool only.
    pub fn accept(
        graph_before: &FinitePosetGraph,
        section_before: &Section,
        graph_after: &FinitePosetGraph,
        section_after: &Section,
        observer: &ObserverSpec,
    ) -> Result<bool, String> {
        Ok(matches!(
            Self::evaluate(
                graph_before,
                section_before,
                graph_after,
                section_after,
                observer,
            )?
            .decision,
            EvaluationDecision::Accept
        ))
    }

    pub fn evaluate_from_omega(
        graph_before: &FinitePosetGraph,
        omega_before: &[f64],
        graph_after: &FinitePosetGraph,
        omega_after: &[f64],
        observer: &ObserverSpec,
    ) -> Result<EvaluationResult, String> {
        let obs_before = crate::obstruction_engine::types::obstruction::Obstruction::with_topology(
            graph_before.clone(),
            omega_before.to_vec(),
        )
        .map_err(|e| format!("before obstruction error: {}", e))?;
        let obs_after = crate::obstruction_engine::types::obstruction::Obstruction::with_topology(
            graph_after.clone(),
            omega_after.to_vec(),
        )
        .map_err(|e| format!("after obstruction error: {}", e))?;

        evaluate_candidate(&obs_before, &obs_after, graph_before, graph_after, observer)
    }
}
