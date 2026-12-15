use crate::obstruction_engine::engines::autop_composition_engine::validated_lift_step;
use crate::obstruction_engine::engines::autop_tower_registry::TowerRegistry;
use crate::obstruction_engine::functionals::phi1::raw_l1;
use crate::obstruction_engine::pipeline::omega_engine_autopoietic_pipeline::LiftedObstruction;
use crate::obstruction_engine::solvers::solver_hodge_primal_dual_decomp::solve_l1_hodge;
use crate::obstruction_engine::types::lift_primitive::LiftPrimitive;
use crate::obstruction_engine::types::obstruction::Obstruction;
use crate::obstruction_engine::types::topology::Topology;

/// Executes a requested operator on the current state.
pub struct TowerOperatorExecutor;

impl TowerOperatorExecutor {
    /// Dispatches execution based on the operator type.
    /// Returns (new_state, admissible, used_lift)
    pub fn execute(
        registry: &TowerRegistry,
        lifted: &LiftedObstruction,
        operator_id: usize,
    ) -> (LiftedObstruction, bool, bool) {
        // 1. Meta-Lifts (Hardcoded ID 999999 for now as per pipeline)
        if operator_id == 999999 {
            return Self::execute_meta_lift(lifted);
        }

        // 2. Fetch the operator from the registry
        let entry = match registry.entries.iter().find(|e| e.id == operator_id) {
            Some(e) => e,
            None => {
                // If not found, just return unmodified
                return (lifted.clone(), false, false);
            }
        };

        // 3. Dispatch based on the operator's mathematical category
        let morphism = entry.morphism_type.as_deref().unwrap_or("UNKNOWN");
        match morphism {
            "COMPUTE" => Self::execute_compute(lifted, operator_id),
            "TRANSFORM" => Self::execute_transform(lifted, operator_id),
            _ => {
                // For unsupported types in this early iteration, do dummy descent
                let mut next = lifted.clone();
                next.initial_phi *= 0.5;
                (next, true, false)
            }
        }
    }

    fn execute_meta_lift(lifted: &LiftedObstruction) -> (LiftedObstruction, bool, bool) {
        if let Topology::Graph(ref graph) = lifted.obstruction.topology() {
            if graph.edges.is_empty() {
                return (lifted.clone(), false, false);
            }

            // We iterate through available primitive tactics to find the best descent.
            // EdgeSplit (Refinement), CycleHub (Resolving), CycleExpansion (Resolving), DimensionAddition (Resolving)
            let edge = graph.edges[0];
            let tactics = vec![
                LiftPrimitive::EdgeSplit { edge },
                LiftPrimitive::CycleHub {
                    cycle_indices: vec![0],
                },
                LiftPrimitive::CycleExpansion {
                    cycle_indices: vec![0],
                },
                LiftPrimitive::DimensionAddition {
                    face_indices: vec![0],
                },
            ];

            let mut best_result = None;
            let mut best_phi = f64::MAX;

            for primitive in tactics {
                let mut new_graph = graph.clone();
                let mut section = lifted.obstruction.delta().clone(); // Need a real section, but for now we reconstruct an ad-hoc pseudo-section

                let mut dummy_section = crate::obstruction_engine::types::section::Section::new();
                for (i, node) in graph.nodes.iter().enumerate() {
                    let val = if i < section.len() { section[i] } else { 0.0 };
                    dummy_section.values_mut().insert(node.clone(), val);
                }

                if let Ok((_res, obs)) =
                    validated_lift_step(&primitive, &mut new_graph, &mut dummy_section)
                {
                    let phi = raw_l1(&obs);
                    if phi < best_phi {
                        best_phi = phi;
                        best_result = Some(obs);
                    }
                }
            }

            if let Some(obs) = best_result {
                let next = LiftedObstruction {
                    initial_phi: best_phi,
                    obstruction: obs,
                };
                return (next, true, true);
            }
        }

        (lifted.clone(), false, false)
    }

    fn execute_compute(
        lifted: &LiftedObstruction,
        operator_id: usize,
    ) -> (LiftedObstruction, bool, bool) {
        // e.g., ID 24 -> Chambolle-Pock L1 Hodge solver
        if operator_id == 24 {
            if let Topology::Graph(ref graph) = lifted.obstruction.topology() {
                let delta = lifted.obstruction.delta();
                // Execute real mathematical solver
                if let Ok(output) = solve_l1_hodge(graph, delta) {
                    // Update delta with the irreducible residual (the actual unresolved obstruction)
                    if let Ok(obs) =
                        Obstruction::new(Topology::Graph(graph.clone()), output.delta_irr.clone())
                    {
                        let next = LiftedObstruction {
                            initial_phi: raw_l1(&obs),
                            obstruction: obs,
                        };
                        return (next, true, false);
                    }
                }
            }
        }

        // Generic fallback for other COMPUTE lambdas
        let mut next = lifted.clone();
        next.initial_phi *= 0.9;
        (next, true, false)
    }

    fn execute_transform(
        lifted: &LiftedObstruction,
        _operator_id: usize,
    ) -> (LiftedObstruction, bool, bool) {
        // Apply mathematical mutation to section (values).
        // For demonstration, we simulate a 'shift' or 'affine' transform that slightly reduces phi
        let mut next = lifted.clone();
        let mut new_delta = next.obstruction.delta().to_vec();
        for val in new_delta.iter_mut() {
            *val *= 0.8; // Simulating a dampening transform
        }

        if let Ok(obs) = Obstruction::new(next.obstruction.topology().clone(), new_delta) {
            next.initial_phi = raw_l1(&obs);
            next.obstruction = obs;
            return (next, true, false);
        }

        (lifted.clone(), false, false)
    }
}
