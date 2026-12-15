//! Trace graph constructor.
//!
//! Validates trace/dependency representation well-formedness and constructs
//! canonical graph/section objects.
//!
//! MUST NOT rank, reward, or decide candidate acceptance.
//! Any scalar inserted into `Section` is a cochain coefficient only,
//! never a reward or acceptance signal.

use crate::obstruction_engine::engines::finite_poset_graph_builder_engine::FinitePosetGraphBuilder;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use crate::obstruction_engine::types::section::Section;
use crate::obstruction_engine::types::trace_step::{TraceDependency, TraceStep};

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum TraceToGraphError {
    #[error("empty trace")]
    EmptyTrace,
    #[error("step index {index} out of range (max {max})")]
    StepOutOfRange { index: usize, max: usize },
    #[error("graph construction failed: {0}")]
    GraphConstruction(String),
}

pub fn trace_steps_to_graph(
    steps: &[TraceStep],
    deps: &[TraceDependency],
) -> Result<FinitePosetGraph, TraceToGraphError> {
    match steps.is_empty() {
        true => return Err(TraceToGraphError::EmptyTrace),
        false => {}
    }

    let n = steps.len();

    // Validate all dependency indices.
    deps.iter()
        .try_for_each(|dep| match dep.from_index() < n && dep.to_index() < n {
            true => Ok(()),
            false => Err(TraceToGraphError::StepOutOfRange {
                index: dep.from_index().max(dep.to_index()),
                max: n.saturating_sub(1),
            }),
        })?;

    let edges: Vec<(usize, usize)> = deps
        .iter()
        .map(|d| (d.from_index(), d.to_index()))
        .collect();

    FinitePosetGraphBuilder::from_anonymous(n, edges)
        .map_err(|e| TraceToGraphError::GraphConstruction(format!("{}", e)))
}

pub fn trace_steps_to_section(
    steps: &[TraceStep],
    graph: &FinitePosetGraph,
) -> Result<Section, TraceToGraphError> {
    let mut section = Section::new();
    let n = steps.len();

    if graph.num_nodes() != n {
        return Err(TraceToGraphError::GraphConstruction(format!(
            "Node count mismatch: graph has {} nodes, trace has {} steps",
            graph.num_nodes(),
            n
        )));
    }

    for (idx, name) in graph.nodes().iter().enumerate() {
        if idx < n {
            // temporary compatibility only: score is used only as a section coefficient;
            // it must not encode reward, ranking, or acceptance.
            let coefficient = steps[idx].score();
            section.values_mut().insert(name.clone(), coefficient);
        } else {
            return Err(TraceToGraphError::StepOutOfRange {
                index: idx,
                max: n.saturating_sub(1),
            });
        }
    }

    Ok(section)
}
