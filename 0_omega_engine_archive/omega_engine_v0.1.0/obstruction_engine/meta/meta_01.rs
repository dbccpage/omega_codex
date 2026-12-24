//! Meta-01: explicit structural lift (`L_h`).
//!
//! This module is the concrete Meta-lift surface in the operator tower.
//! It applies a declared lift primitive to a carrier and emits a typed witness
//! of that carrier extension.
//!
//! It does not search for a lift, decide when lift is appropriate, transport
//! section values, or compute/validate `Phi`.

use crate::obstruction_engine::types::cycle_lift_result::CycleLiftResult;
use crate::obstruction_engine::types::cycle_lift_spec::CycleLiftSpec;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use crate::obstruction_engine::types::lift_primitive::{LiftPrimitive, LiftResult};
use crate::obstruction_engine::types::obstruction::Obstruction;
use crate::obstruction_engine::types::section::Section;
use crate::obstruction_engine::types::topology::Topology;
use std::collections::HashSet;
#[derive(Debug, Clone, PartialEq)]
pub enum Meta01Error {
    EmptyCycle,
    CycleTooShort(usize),
    NonFiniteLiftScale(f64),
    UnknownNodeIndex { index: usize, node_count: usize },
    DuplicateCycleIndex(usize),
    DuplicateNodeName(String),
    MissingSectionValue(String),
}

/// Explicit request to perform a Meta lift on a carrier.
#[derive(Debug, Clone, PartialEq)]
pub struct MetaLiftRequest {
    pub primitive: LiftPrimitive,
    pub carrier: FinitePosetGraph,
}

/// Explicit outcome of Meta lift execution.
#[derive(Debug, Clone, PartialEq)]
pub struct MetaLiftOutcome {
    pub lifted_carrier: FinitePosetGraph,
    pub witness: LiftResult,
}

/// Pure Meta-lift entry point returning a new carrier plus witness.
pub fn execute_meta_lift(request: &MetaLiftRequest) -> Result<MetaLiftOutcome, ApplyLiftError> {
    let mut lifted_carrier = request.carrier.clone();
    let witness = apply_lift(&request.primitive, &mut lifted_carrier)?;
    Ok(MetaLiftOutcome {
        lifted_carrier,
        witness,
    })
}

pub fn apply_cycle_expansion(
    graph: &mut FinitePosetGraph,
    spec: &CycleLiftSpec,
) -> Result<CycleLiftResult, Meta01Error> {
    validate_inputs(graph, spec)?;

    let existing_node_names: HashSet<String> = graph.nodes().iter().cloned().collect();
    if existing_node_names.len() != graph.nodes().len() {
        if let Some(name) = find_duplicate_name(graph.nodes()) {
            return Err(Meta01Error::DuplicateNodeName(name));
        }
    }

    let mut created_node_names = Vec::with_capacity(spec.cycle_node_indices().len());
    let mut added_edges = 0usize;

    for &idx in spec.cycle_node_indices() {
        let original = graph.nodes()[idx].clone();
        let lifted = unique_lifted_name(&original, &existing_node_names, &created_node_names);

        let new_idx = graph.nodes.len();
        graph.node_index.insert(lifted.clone(), new_idx);
        graph.nodes.push(lifted.clone());

        let original_idx = *graph.node_index.get(&original).unwrap();
        graph.edges.push((original_idx, new_idx));

        created_node_names.push(lifted);
        added_edges += 1;
    }

    for i in 0..created_node_names.len() {
        let a = created_node_names[i].clone();
        let b = created_node_names[(i + 1) % created_node_names.len()].clone();

        let a_idx = *graph.node_index.get(&a).unwrap();
        let b_idx = *graph.node_index.get(&b).unwrap();

        graph.edges.push((a_idx, b_idx));
        added_edges += 1;
    }

    Ok(CycleLiftResult::new(
        created_node_names.len(),
        added_edges,
        0, // Expansion doesn't natively remove edges (though we could refine this)
        created_node_names,
    )
    .unwrap())
}

pub fn apply_cycle_hub(
    graph: &mut FinitePosetGraph,
    spec: &CycleLiftSpec,
) -> Result<CycleLiftResult, Meta01Error> {
    validate_inputs(graph, spec)?;

    let existing_node_names: HashSet<String> = graph.nodes().iter().cloned().collect();
    if existing_node_names.len() != graph.nodes().len() {
        if let Some(name) = find_duplicate_name(graph.nodes()) {
            return Err(Meta01Error::DuplicateNodeName(name));
        }
    }

    let cycle_indices = spec.cycle_node_indices();

    // Create base hub name
    let mut hub_name = String::from("hub");
    for &idx in cycle_indices {
        hub_name.push('_');
        hub_name.push_str(&idx.to_string());
    }

    // Ensure unique name natively
    let mut final_hub_name = hub_name.clone();
    let mut k = 1;
    while existing_node_names.contains(&final_hub_name) {
        final_hub_name = format!("{}_{}", hub_name, k);
        k += 1;
    }

    // Insert hub
    let hub_idx = graph.nodes().len();
    graph.node_index.insert(final_hub_name.clone(), hub_idx);
    graph.nodes.push(final_hub_name.clone());

    // Connect hub to cycle nodes
    let mut added_edges = 0;
    for &idx in cycle_indices {
        graph.edges.push((idx, hub_idx));
        added_edges += 1;
    }

    // Remove original cycle edges to kill the cycle (β1 drops to 0)
    let mut removed_edges = 0;
    for i in 0..cycle_indices.len() {
        let u = cycle_indices[i];
        let v = cycle_indices[(i + 1) % cycle_indices.len()];
        // Keep edges that are NOT part of the directed cycle step
        graph.edges.retain(|e| {
            if e.0 == u && e.1 == v {
                removed_edges += 1;
                false
            } else {
                true
            }
        });
    }

    Ok(CycleLiftResult::new(1, added_edges, removed_edges, vec![final_hub_name]).unwrap())
}

fn validate_inputs(graph: &FinitePosetGraph, spec: &CycleLiftSpec) -> Result<(), Meta01Error> {
    if spec.cycle_node_indices().is_empty() {
        return Err(Meta01Error::EmptyCycle);
    }
    if spec.cycle_node_indices().len() < 3 {
        return Err(Meta01Error::CycleTooShort(spec.cycle_node_indices().len()));
    }
    if !spec.lift_scale().is_finite() {
        return Err(Meta01Error::NonFiniteLiftScale(spec.lift_scale()));
    }

    let mut seen = HashSet::new();
    for &idx in spec.cycle_node_indices() {
        if idx >= graph.nodes().len() {
            return Err(Meta01Error::UnknownNodeIndex {
                index: idx,
                node_count: graph.nodes().len(),
            });
        }
        if !seen.insert(idx) {
            return Err(Meta01Error::DuplicateCycleIndex(idx));
        }
    }

    Ok(())
}

fn unique_lifted_name(original: &str, existing: &HashSet<String>, created: &[String]) -> String {
    let created_set: HashSet<&str> = created.iter().map(String::as_str).collect();

    let base = format!("{original}^");
    if !existing.contains(&base) && !created_set.contains(base.as_str()) {
        return base;
    }

    let mut k = 1usize;
    loop {
        let candidate = format!("{original}^{k}");
        if !existing.contains(&candidate) && !created_set.contains(candidate.as_str()) {
            return candidate;
        }
        k += 1;
    }
}

fn find_duplicate_name(names: &[String]) -> Option<String> {
    let mut seen = HashSet::new();
    for name in names {
        if !seen.insert(name.clone()) {
            return Some(name.clone());
        }
    }
    None
}

// ─── Typed Lift Dispatch ─────────────────────────────────────────────────────

/// Errors from applying a lift primitive.
#[derive(Debug, Clone, PartialEq)]
pub enum ApplyLiftError {
    /// The underlying structural mutation failed.
    MutationFailed(Meta01Error),
    EdgeSplitNotImplemented,
}

impl std::fmt::Display for ApplyLiftError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MutationFailed(e) => write!(f, "Lift mutation failed: {e:?}"),
            Self::EdgeSplitNotImplemented => {
                write!(f, "EdgeSplit primitive not yet implemented in engine")
            }
        }
    }
}

/// Low-level in-place lift executor used by engine/composition integration.
///
/// Prefer `execute_meta_lift` when the caller wants the explicit Meta contract
/// surface (`LiftRequest -> LiftedCarrier + Witness`).
pub fn apply_lift(
    primitive: &LiftPrimitive,
    graph: &mut FinitePosetGraph,
) -> Result<LiftResult, ApplyLiftError> {
    match primitive {
        LiftPrimitive::CycleHub { cycle_indices } => {
            let spec = CycleLiftSpec::new(cycle_indices.clone(), 1.0)
                .map_err(|_| ApplyLiftError::MutationFailed(Meta01Error::EmptyCycle))?;
            let clr = apply_cycle_hub(graph, &spec).map_err(ApplyLiftError::MutationFailed)?;
            Ok(LiftResult {
                primitive: primitive.clone(),
                added_nodes: clr.added_nodes(),
                added_edges: clr.added_edges(),
                removed_edges: clr.removed_edges(),
                created_node_names: clr.created_node_names().to_vec(),
            })
        }
        LiftPrimitive::CycleExpansion { cycle_indices } => {
            let spec = CycleLiftSpec::new(cycle_indices.clone(), 1.0)
                .map_err(|_| ApplyLiftError::MutationFailed(Meta01Error::EmptyCycle))?;
            let clr =
                apply_cycle_expansion(graph, &spec).map_err(ApplyLiftError::MutationFailed)?;
            Ok(LiftResult {
                primitive: primitive.clone(),
                added_nodes: clr.added_nodes(),
                added_edges: clr.added_edges(),
                removed_edges: clr.removed_edges(),
                created_node_names: clr.created_node_names().to_vec(),
            })
        }
        LiftPrimitive::EdgeSplit { edge } => {
            let u = edge.0;
            let v = edge.1;

            if u >= graph.nodes.len() || v >= graph.nodes.len() {
                return Err(ApplyLiftError::MutationFailed(
                    Meta01Error::UnknownNodeIndex {
                        index: usize::MAX,
                        node_count: graph.nodes.len(),
                    },
                ));
            }

            let src_name = graph.nodes[u].clone();
            let dst_name = graph.nodes[v].clone();
            let split_name = format!("{}^{}^split", src_name, dst_name);

            let w_idx = graph.nodes.len();
            graph.nodes.push(split_name.clone());
            graph.node_index.insert(split_name.clone(), w_idx);

            // Remove old edge.
            graph.edges.retain(|e| !(e.0 == u && e.1 == v));

            // Add two new edges
            graph.edges.push((u, w_idx));
            graph.edges.push((w_idx, v));

            Ok(LiftResult {
                primitive: primitive.clone(),
                added_nodes: 1,
                added_edges: 2,
                removed_edges: 1,
                created_node_names: vec![split_name],
            })
        }
        LiftPrimitive::DimensionAddition { face_indices } => {
            // Dimension addition: add higher-dimensional simplex to kill homological class.
            // For now, treat as a structural stub — real 2-simplex insertion is future work.
            if face_indices.is_empty() {
                return Err(ApplyLiftError::MutationFailed(Meta01Error::EmptyCycle));
            }
            Ok(LiftResult {
                primitive: primitive.clone(),
                added_nodes: 0,
                added_edges: 0,
                removed_edges: 0,
                created_node_names: vec![],
            })
        }
    }
}

// ─── Causal Closure Mechanics ───────────────────────────────────────────────

/// Recompute δ = d₀s from the current graph + section.
/// Edge orientation is the graph's stored orientation: u -> v gives s(v) - s(u).
pub fn recompute_delta(graph: &FinitePosetGraph, section: &Section) -> Result<Vec<f64>, String> {
    let mut delta = Vec::with_capacity(graph.edges.len());

    for &(u, v) in &graph.edges {
        let src_name = &graph.nodes[u];
        let dst_name = &graph.nodes[v];

        let s_u = section
            .value(src_name)
            .ok_or_else(|| format!("Missing section value for source node '{}'", src_name))?;
        let s_v = section
            .value(dst_name)
            .ok_or_else(|| format!("Missing section value for target node '{}'", dst_name))?;

        let d = s_v - s_u;
        if !d.is_finite() {
            return Err(format!("Non-finite δ on edge {} -> {}", src_name, dst_name));
        }
        delta.push(d);
    }

    Ok(delta)
}
pub fn obstruction_from_graph_and_section(
    graph: &FinitePosetGraph,
    section: &Section,
) -> Result<Obstruction, String> {
    let delta = recompute_delta(graph, section)?;
    Obstruction::new(Topology::Graph(graph.clone()), delta).map_err(|e| e.to_string())
}
