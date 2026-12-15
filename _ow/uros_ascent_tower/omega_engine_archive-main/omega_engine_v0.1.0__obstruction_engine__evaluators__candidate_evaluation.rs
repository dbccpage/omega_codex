use crate::obstruction_engine::functionals::gamma2::{gamma2, r_cl};
use crate::obstruction_engine::functionals::phi1::{phi1_hodge, residual_l1};
use crate::obstruction_engine::functionals::xi::xi_representative_distortion_graph_only;
use crate::obstruction_engine::types::obstruction::Obstruction;
use crate::obstruction_engine::types::{FinitePosetGraph, TwoCellComplex};

use super::descent_evaluator::{DescentConfig, DescentEvaluator, ObstructionCoordinates};
use super::evaluation_result::EvaluationResult;
use super::observer_spec::ObserverSpec;

/// Evaluate a candidate transition using the 017 four-part lawful evaluation.
///
/// This is the ONLY acceptance law in the system.
///
/// Accept iff:
///   1. Phi1 strictly decreases AND R_cl <= R_cl_max
///   OR 2. Phi1 unchanged AND Gamma2 strictly decreases
///   OR 3. Phi1 unchanged AND Gamma2 unchanged AND Xi strictly decreases
pub fn evaluate_candidate(
    obs_before: &Obstruction,
    obs_after: &Obstruction,
    graph_before: &FinitePosetGraph,
    graph_after: &FinitePosetGraph,
    observer: &ObserverSpec,
) -> Result<EvaluationResult, String> {
    let hodge_before = phi1_hodge(graph_before, obs_before.delta())
        .map_err(|err| format!("before phi1 hodge error: {}", err))?;
    let hodge_after = phi1_hodge(graph_after, obs_after.delta())
        .map_err(|err| format!("after phi1 hodge error: {}", err))?;

    let phi_before = residual_l1(&hodge_before.delta_irr);
    let phi_after = residual_l1(&hodge_after.delta_irr);

    let complex_before = TwoCellComplex {
        graph: graph_before.clone(),
        two_cells: vec![],
    };

    let complex_after = TwoCellComplex {
        graph: graph_after.clone(),
        two_cells: vec![],
    };

    let gamma_before = gamma2(&complex_before, &hodge_before.delta_irr)
        .map_err(|err| format!("gamma2 before error: {}", err))?;
    let gamma_after = gamma2(&complex_after, &hodge_after.delta_irr)
        .map_err(|err| format!("gamma2 after error: {}", err))?;

    let xi_before = xi_representative_distortion_graph_only(
        graph_before.node_count(),
        graph_before.edges(),
        obs_before.delta(),
    )?;

    let xi_after = xi_representative_distortion_graph_only(
        graph_after.node_count(),
        graph_after.edges(),
        obs_after.delta(),
    )?;

    let r_cl_before = r_cl(phi_before, gamma_before, observer.eps)
        .map_err(|err| format!("r_cl before error: {}", err))?;
    let r_cl_after = r_cl(phi_after, gamma_after, observer.eps)
        .map_err(|err| format!("r_cl after error: {}", err))?;

    let coords_before = ObstructionCoordinates {
        phi_1: phi_before,
        gamma_2: gamma_before,
        r_cl: r_cl_before,
        xi: xi_before,
        phi_1_solver: phi_before,
    };

    let coords_after = ObstructionCoordinates {
        phi_1: phi_after,
        gamma_2: gamma_after,
        r_cl: r_cl_after,
        xi: xi_after,
        phi_1_solver: phi_after,
    };

    let config = DescentConfig {
        eps: observer.eps,
        r_cl_max: observer.r_cl_max,
    };

    let (decision, reason) = DescentEvaluator::accept(coords_before, coords_after, &config);

    Ok(EvaluationResult {
        decision,
        phi_before,
        phi_after,
        gamma_before,
        gamma_after,
        r_cl_before,
        r_cl_after,
        xi_before,
        xi_after,
        reason,
    })
}
