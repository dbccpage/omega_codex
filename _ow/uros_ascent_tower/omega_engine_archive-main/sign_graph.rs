//! Sign-structure and sign-graph diagnostics.
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - pruning
//! - branching
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

use crate::obstruction_engine::types::sign_graph_types::HamiltonianDescriptor;
use crate::obstruction_engine::types::sign_graph_types::SignedGraph;

#[derive(Debug, Clone)]
pub struct SignStructureDiagnostic {
    pub signed_edge_count: usize,
    pub total_edges: usize,
    /// Diagnostic only. MUST NOT be used for acceptance, ranking, or branching.
    pub is_sign_free_flag: bool,
    /// Diagnostic rendering only. MUST NOT be parsed for decision logic.
    pub explanation: String,
}

pub fn sign_structure_observable(desc: &HamiltonianDescriptor) -> SignStructureDiagnostic {
    let total_edges = desc.adjacency.len();

    let signed_edge_count = desc
        .edge_signs
        .as_ref()
        .map(|signs| signs.iter().filter(|&&s| s != 0).count())
        .unwrap_or(0);

    let is_sign_free_flag = signed_edge_count == 0;

    let explanation = if is_sign_free_flag {
        "No signed edges remain.".to_string()
    } else {
        format!("{signed_edge_count} signed edges remain.")
    };

    SignStructureDiagnostic {
        signed_edge_count,
        total_edges,
        is_sign_free_flag,
        explanation,
    }
}

#[derive(Debug, Clone)]
pub struct SignGraphDiagnostic {
    pub sign_disagreement_edges: usize,
    pub total_variation_observable: f64,
}

pub fn count_sign_disagreement_edges_observable(graph: &SignedGraph) -> usize {
    graph
        .edges
        .iter()
        .map(|&(u, v)| {
            assert!(
                u < graph.signs.len() && v < graph.signs.len(),
                "edge index out of bounds"
            );
            usize::from(graph.signs[u] != graph.signs[v])
        })
        .sum()
}

pub fn total_variation_observable(graph: &SignedGraph) -> f64 {
    count_sign_disagreement_edges_observable(graph) as f64
}

pub fn sign_graph_observable(graph: &SignedGraph) -> SignGraphDiagnostic {
    SignGraphDiagnostic {
        sign_disagreement_edges: count_sign_disagreement_edges_observable(graph),
        total_variation_observable: total_variation_observable(graph),
    }
}

pub fn sign_descriptor_observable(desc: &HamiltonianDescriptor) -> String {
    let n_negative = desc
        .edge_signs
        .as_ref()
        .map(|signs| signs.iter().filter(|&&s| s != 0).count())
        .unwrap_or(0);

    if n_negative == 0 {
        "All coupling signs are non-negative; diagnostic sign-free flag is true.".to_string()
    } else {
        format!("{n_negative} signed edges remain after diagnostic symmetry analysis.")
    }
}

#[deprecated(note = "Use count_sign_disagreement_edges_observable; diagnostic only.")]
pub fn count_sign_disagreement_edges(graph: &SignedGraph) -> usize {
    count_sign_disagreement_edges_observable(graph)
}

#[deprecated(note = "Use total_variation_observable; diagnostic only.")]
pub fn compute_tv(graph: &SignedGraph) -> f64 {
    total_variation_observable(graph)
}
