//! Metamorphic structural transforms.
//!
//! These transforms generate equivalent representations or orientation
//! variants. They do not evaluate whether a candidate is better.

use std::collections::HashMap;

use crate::obstruction_engine::generators::CandidateGenerator;
use crate::obstruction_engine::searches::beam::OmegaRawCandidate;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MetamorphicTransform {
    CanonicalEdgeOrder,
    RenameNodesSequential,
    ReverseAllEdgesAndNegateTau,
}

impl MetamorphicTransform {
    pub fn apply(&self, state: &OmegaRawCandidate) -> Result<OmegaRawCandidate, String> {
        match self {
            MetamorphicTransform::CanonicalEdgeOrder => canonical_edge_order(state),
            MetamorphicTransform::RenameNodesSequential => rename_nodes_sequential(state),
            MetamorphicTransform::ReverseAllEdgesAndNegateTau => {
                reverse_all_edges_and_negate_tau(state)
            }
        }
    }
}

#[derive(Clone, Debug)]
pub struct MetamorphicGenerator {
    pub transforms: Vec<MetamorphicTransform>,
}

impl Default for MetamorphicGenerator {
    fn default() -> Self {
        Self {
            transforms: vec![
                MetamorphicTransform::CanonicalEdgeOrder,
                MetamorphicTransform::RenameNodesSequential,
                MetamorphicTransform::ReverseAllEdgesAndNegateTau,
            ],
        }
    }
}

impl CandidateGenerator<OmegaRawCandidate, OmegaRawCandidate> for MetamorphicGenerator {
    fn generate(&self, state: &OmegaRawCandidate) -> Vec<OmegaRawCandidate> {
        self.transforms
            .iter()
            .filter_map(|transform| transform.apply(state).ok())
            .collect()
    }
}

fn canonical_edge_order(state: &OmegaRawCandidate) -> Result<OmegaRawCandidate, String> {
    if state.tau.len() != state.graph.num_edges() {
        return Err("tau length must match edge count".to_string());
    }

    let mut zipped: Vec<((usize, usize), f64)> = state
        .graph
        .edges()
        .iter()
        .copied()
        .zip(state.tau.iter().copied())
        .collect();

    zipped.sort_by_key(|(edge, _)| *edge);

    let edges: Vec<(usize, usize)> = zipped.iter().map(|(edge, _)| *edge).collect();
    let tau: Vec<f64> = zipped.into_iter().map(|(_, value)| value).collect();

    let graph = FinitePosetGraph::new(
        state.graph.nodes().to_vec(),
        state.graph.node_index().clone(),
        edges,
    )
    .map_err(|error| error.to_string())?;

    Ok(OmegaRawCandidate { graph, tau })
}

fn rename_nodes_sequential(state: &OmegaRawCandidate) -> Result<OmegaRawCandidate, String> {
    let nodes: Vec<String> = (0..state.graph.num_nodes())
        .map(|idx| format!("v{idx}"))
        .collect();
    let node_index: HashMap<String, usize> = nodes
        .iter()
        .enumerate()
        .map(|(idx, name)| (name.clone(), idx))
        .collect();

    let graph = FinitePosetGraph::new(nodes, node_index, state.graph.edges().to_vec())
        .map_err(|error| error.to_string())?;

    Ok(OmegaRawCandidate {
        graph,
        tau: state.tau.clone(),
    })
}

fn reverse_all_edges_and_negate_tau(
    state: &OmegaRawCandidate,
) -> Result<OmegaRawCandidate, String> {
    if state.tau.len() != state.graph.num_edges() {
        return Err("tau length must match edge count".to_string());
    }

    let edges: Vec<(usize, usize)> = state.graph.edges().iter().map(|(u, v)| (*v, *u)).collect();
    let tau: Vec<f64> = state.tau.iter().map(|value| -*value).collect();

    let graph = FinitePosetGraph::new(
        state.graph.nodes().to_vec(),
        state.graph.node_index().clone(),
        edges,
    )
    .map_err(|error| error.to_string())?;

    Ok(OmegaRawCandidate { graph, tau })
}
