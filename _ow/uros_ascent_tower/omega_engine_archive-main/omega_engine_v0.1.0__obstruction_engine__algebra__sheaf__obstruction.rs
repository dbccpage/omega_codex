// Stub file: obstruction.rs

use crate::obstruction_engine::algebra::homological::coboundary::coboundary_0;
use crate::obstruction_engine::algebra::sheaf::section::section_to_vector;
use crate::obstruction_engine::operators::lambdas::lambda_graph::graph_from_poset;
use crate::obstruction_engine::types::{FinitePosetGraph, Obstruction, ObstructionError, Section};

pub fn obstruction_from_graph(
    graph: &FinitePosetGraph,
    delta: Vec<f64>,
) -> Result<Obstruction, ObstructionError> {
    Obstruction::with_topology(graph.clone(), delta)
}

pub fn obstruction_from_graph_section(
    graph: &FinitePosetGraph,
    section: &Section,
) -> Result<Obstruction, ObstructionError> {
    let values = section_to_vector(graph, section)?;
    let delta = coboundary_0(graph.edges(), &values, graph.num_nodes());
    Obstruction::with_topology(graph.clone(), delta)
}

pub fn obstruction_from_section(
    poset: &FinitePosetGraph,
    section: &Section,
) -> Result<Obstruction, ObstructionError> {
    let graph = graph_from_poset(poset)
        .map_err(|err| ObstructionError::DimensionMismatch(err.to_string()))?;

    obstruction_from_graph_section(&graph, section)
}
