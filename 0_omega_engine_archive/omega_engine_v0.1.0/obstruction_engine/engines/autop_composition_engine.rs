use crate::obstruction_engine::meta::meta_01::{apply_lift, obstruction_from_graph_and_section};
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use crate::obstruction_engine::types::lift_primitive::LiftPrimitive;
use crate::obstruction_engine::types::obstruction::Obstruction;
use crate::obstruction_engine::types::section::Section;

fn compute_local_phi_over_new_support(
    new_graph: &FinitePosetGraph,
    section: &Section,
    new_support_set: &std::collections::HashSet<&str>,
) -> f64 {
    let mut local_phi = 0.0;
    for &(u, v) in &new_graph.edges {
        let src = &new_graph.nodes[u];
        let dst = &new_graph.nodes[v];

        if new_support_set.contains(src.as_str()) || new_support_set.contains(dst.as_str()) {
            let s_u = section.value(src).unwrap_or(0.0);
            let s_v = section.value(dst).unwrap_or(0.0);
            local_phi += (s_v - s_u).abs();
        }
    }
    local_phi
}

/// Preserve old section values. For newly added nodes, iteratively minimize the L1 gradient
/// objective (Φ = ||d0 s||1) using deterministic joint median coordinate descent.
/// This acts as the formal Ext(P,s,Λ) local optimizer mapping topology -> energy minimum.
pub fn extend_section_after_lift(
    old_nodes: &[String],
    new_graph: &FinitePosetGraph,
    section: &mut Section,
) -> Result<(), String> {
    let old: std::collections::HashSet<&str> = old_nodes.iter().map(|s| s.as_str()).collect();

    // Identify new support nodes and initialize them from fixed connections
    let mut new_support = Vec::new();
    for node in &new_graph.nodes {
        if !old.contains(node.as_str()) {
            new_support.push(node.clone());
            if section.value(node).is_none() {
                // To avoid L1 coordinate descent dead-traps (where coupled 0.0 values pin each other),
                // we seed geometrically from the fixed roots.
                let mut fixed_vals = Vec::new();
                for &(u, v) in &new_graph.edges {
                    let src = &new_graph.nodes[u];
                    let dst = &new_graph.nodes[v];

                    if src == node && old.contains(dst.as_str()) {
                        if let Some(val) = section.value(dst) {
                            fixed_vals.push(val);
                        }
                    } else if dst == node && old.contains(src.as_str()) {
                        if let Some(val) = section.value(src) {
                            fixed_vals.push(val);
                        }
                    }
                }

                let init = if fixed_vals.is_empty() {
                    0.0
                } else {
                    fixed_vals
                        .sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
                    let len = fixed_vals.len();
                    if len % 2 == 1 {
                        fixed_vals[len / 2]
                    } else {
                        (fixed_vals[len / 2 - 1] + fixed_vals[len / 2]) / 2.0
                    }
                };
                section.values_mut().insert(node.clone(), init);
            }
        }
    }

    if new_support.is_empty() {
        return Ok(());
    }

    // Sort to canonicalize iteration order for deterministic sweeps
    new_support.sort();
    let new_support_set: std::collections::HashSet<&str> =
        new_support.iter().map(|s| s.as_str()).collect();

    let max_iters = 1000;
    let eps = 1e-9;
    let mut completed_iters = 0;
    let mut final_max_change = 0.0;

    for iter in 0..max_iters {
        let mut max_change = 0.0_f64;
        let local_phi_before =
            compute_local_phi_over_new_support(new_graph, section, &new_support_set);

        for node in &new_support {
            let mut neighbor_vals = Vec::new();

            // Gather all current incident values (both frozen older nodes and dynamically relaxing new nodes)
            for &(u, v) in &new_graph.edges {
                let src = &new_graph.nodes[u];
                let dst = &new_graph.nodes[v];

                if src == node {
                    if let Some(val) = section.value(dst) {
                        neighbor_vals.push(val);
                    }
                } else if dst == node {
                    if let Some(val) = section.value(src) {
                        neighbor_vals.push(val);
                    }
                }
            }

            if !neighbor_vals.is_empty() {
                // Determine L1-minimizing median
                neighbor_vals.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
                let len = neighbor_vals.len();
                let median = if len % 2 == 1 {
                    neighbor_vals[len / 2]
                } else {
                    let mid = len / 2;
                    (neighbor_vals[mid - 1] + neighbor_vals[mid]) / 2.0
                };

                let old_val = section.value(node).unwrap_or(0.0);
                let diff = (old_val - median).abs();
                if diff > max_change {
                    max_change = diff;
                }

                // Deterministic local update
                section.values_mut().insert(node.clone(), median);
            }
        }

        let local_phi_after =
            compute_local_phi_over_new_support(new_graph, section, &new_support_set);
        if local_phi_after > local_phi_before + 1e-9 {
            return Err(format!(
                "Iterative sweep increased local Phi objective. before={}, after={}",
                local_phi_before, local_phi_after
            ));
        }

        completed_iters = iter + 1;
        final_max_change = max_change;

        if max_change < eps {
            break; // Global optimum reached
        }

        if completed_iters == max_iters {
            return Err(format!(
                "Local extension solver failed to converge after {} iterations; residual max_change={}",
                max_iters, max_change
            ));
        }
    }

    println!(
        "TRACE : ↳ [extend_section_after_lift] Converged in {} iterations (max_change={:e})",
        completed_iters, final_max_change
    );

    Ok(())
}

#[derive(Debug, Clone)]
pub struct LiftApplicationResult {
    pub added_nodes: usize,
    pub added_edges: usize,
    pub created_node_names: Vec<String>,
    pub old_node_names: Vec<String>,
}

pub fn apply_lift_and_recompute(
    primitive: &LiftPrimitive,
    graph: &mut FinitePosetGraph,
    section: &mut Section,
) -> Result<(LiftApplicationResult, Obstruction), String> {
    let old_node_names = graph.nodes.clone();

    let lift_result = apply_lift(primitive, graph).map_err(|e| format!("{:?}", e))?;

    extend_section_after_lift(&old_node_names, graph, section)?;
    let obs_after = obstruction_from_graph_and_section(graph, section)?;

    Ok((
        LiftApplicationResult {
            added_nodes: lift_result.added_nodes,
            added_edges: lift_result.added_edges,
            created_node_names: lift_result.created_node_names,
            old_node_names,
        },
        obs_after,
    ))
}

/// Engine-side executor for a declared Meta lift.
///
/// The registry/pipeline decides that `L_h` is admissible and should be used.
/// This function performs the post-lift section transport and obstruction
/// recomputation on top of the already-declared primitive.
pub fn validated_lift_step(
    primitive: &LiftPrimitive,
    graph: &mut FinitePosetGraph,
    section: &mut Section,
) -> Result<(LiftApplicationResult, Obstruction), String> {
    let (info, obs_after) = apply_lift_and_recompute(primitive, graph, section)?;
    Ok((info, obs_after))
}
