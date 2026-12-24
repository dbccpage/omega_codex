// Stub file: section.rs

use crate::obstruction_engine::types::{FinitePosetGraph, ObstructionError, Section};

pub fn section_to_vector(
    graph: &FinitePosetGraph,
    section: &Section,
) -> Result<Vec<f64>, ObstructionError> {
    if graph.node_index().len() != section.len() {
        return Err(ObstructionError::DimensionMismatch(
            "section cover is not exact".into(),
        ));
    }

    let mut values = vec![0.0; graph.num_nodes()];

    for (node, &index) in graph.node_index() {
        let value = section
            .value(node)
            .ok_or_else(|| ObstructionError::DimensionMismatch(format!("missing node {node}")))?;

        if !value.is_finite() {
            return Err(ObstructionError::NonFinite(format!(
                "non-finite section value at {node}"
            )));
        }

        values[index] = value;
    }

    Ok(values)
}
