//! Structural candidate generator.
//!
//! Produces unscored graph/tau candidates only. This module must not call
//! solvers, compute utilities, rank candidates, or gate candidates.

use crate::obstruction_engine::generators::CandidateGenerator;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;

#[derive(Clone, Debug)]
pub struct OmegaRawCandidate {
    pub graph: FinitePosetGraph,
    pub tau: Vec<f64>,
}

#[derive(Clone, Debug)]
pub enum OmegaAction {
    Bridge,
    Split,
    Sequence,
    Disambiguate,
    Decompose,
    Reconcile,
    LogicalRepair,
}

pub fn apply_structural_operator(
    graph: &FinitePosetGraph,
    tau: &[f64],
    action: &OmegaAction,
) -> Result<(FinitePosetGraph, Vec<f64>), String> {
    let mut next_nodes = graph.nodes().to_vec();
    let mut next_edges = graph.edges().to_vec();
    let mut next_tau = tau.to_vec();

    match action {
        OmegaAction::Decompose | OmegaAction::Split => {
            let v_idx = next_nodes.len();
            next_nodes.push(format!("v{}", v_idx));
            if v_idx > 0 {
                next_edges.push((v_idx - 1, v_idx));
                next_tau.push(0.0);
            }
        }
        OmegaAction::Bridge | OmegaAction::Sequence => {
            if next_nodes.len() > 1 {
                next_edges.push((0, next_nodes.len() - 1));
                next_tau.push(0.0);
            }
        }
        OmegaAction::Disambiguate | OmegaAction::Reconcile => {
            if !next_edges.is_empty() {
                next_edges.pop();
                next_tau.pop();
            }
        }
        OmegaAction::LogicalRepair => {}
    }

    let mut next_node_idx = std::collections::HashMap::new();
    for (i, name) in next_nodes.iter().enumerate() {
        next_node_idx.insert(name.clone(), i);
    }

    let mut e_set = std::collections::HashSet::new();
    let mut final_edges = Vec::new();
    let mut final_tau = Vec::new();

    for (i, e) in next_edges.into_iter().enumerate() {
        if e.0 != e.1 && e.0 < next_nodes.len() && e.1 < next_nodes.len() && e_set.insert(e) {
            final_edges.push(e);
            final_tau.push(*next_tau.get(i).unwrap_or(&0.0));
        }
    }

    FinitePosetGraph::new(next_nodes, next_node_idx, final_edges)
        .map(|g| (g, final_tau))
        .map_err(|e| e.to_string())
}

pub fn apply_logical_repair(
    graph: &FinitePosetGraph,
    tau: &[f64],
) -> Result<(FinitePosetGraph, Vec<f64>), String> {
    Ok((graph.clone(), tau.to_vec()))
}

pub fn apply_omega_action(
    state: &OmegaRawCandidate,
    action: &OmegaAction,
) -> Result<OmegaRawCandidate, String> {
    let (graph, tau) = match action {
        OmegaAction::Bridge
        | OmegaAction::Split
        | OmegaAction::Sequence
        | OmegaAction::Disambiguate
        | OmegaAction::Decompose
        | OmegaAction::Reconcile => apply_structural_operator(&state.graph, &state.tau, action)?,
        OmegaAction::LogicalRepair => apply_logical_repair(&state.graph, &state.tau)?,
    };

    Ok(OmegaRawCandidate { graph, tau })
}

pub struct StructuralCandidateGenerator {
    pub actions: Vec<OmegaAction>,
}

impl Default for StructuralCandidateGenerator {
    fn default() -> Self {
        Self {
            actions: vec![
                OmegaAction::Bridge,
                OmegaAction::Split,
                OmegaAction::Sequence,
                OmegaAction::Disambiguate,
                OmegaAction::Decompose,
                OmegaAction::Reconcile,
                OmegaAction::LogicalRepair,
            ],
        }
    }
}

impl CandidateGenerator<OmegaRawCandidate, OmegaRawCandidate> for StructuralCandidateGenerator {
    fn generate(&self, state: &OmegaRawCandidate) -> Vec<OmegaRawCandidate> {
        let mut out = Vec::new();

        for action in &self.actions {
            if let Ok(child) = apply_omega_action(state, action) {
                out.push(child);
            }
        }

        out
    }
}

#[deprecated(note = "Use StructuralCandidateGenerator; beam scoring has been removed.")]
pub type BeamMctsHybridGenerator = StructuralCandidateGenerator;
