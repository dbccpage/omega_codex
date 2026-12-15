use crate::obstruction_engine::types::{FinitePosetGraph, FinitePosetGraphError};
use std::collections::HashMap;

pub fn graph_from_poset(
    poset: &FinitePosetGraph,
) -> Result<FinitePosetGraph, FinitePosetGraphError> {
    Ok(poset.clone())
}

pub fn graph_from_edges(
    nodes: &[String],
    edges: &[(String, String)],
) -> Result<FinitePosetGraph, FinitePosetGraphError> {
    let node_index: HashMap<String, usize> = nodes
        .iter()
        .enumerate()
        .map(|(index, name)| (name.clone(), index))
        .collect();

    let indexed_edges = edges
        .iter()
        .map(|(source, target)| {
            Ok((
                *node_index
                    .get(source)
                    .ok_or(FinitePosetGraphError::InvalidNodeIndex)?,
                *node_index
                    .get(target)
                    .ok_or(FinitePosetGraphError::InvalidNodeIndex)?,
            ))
        })
        .collect::<Result<Vec<_>, FinitePosetGraphError>>()?;

    FinitePosetGraph::new(nodes.to_vec(), node_index, indexed_edges)
}
