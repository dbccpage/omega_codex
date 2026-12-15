use crate::obstruction_engine::meta::meta_01::obstruction_from_graph_and_section;
use crate::obstruction_engine::operators::lambdas::lambda_compute_exact_from_potential::compute_exact_from_potential;
use crate::obstruction_engine::solvers::solver_hodge_primal_dual_decomp::solve_l1_hodge;
use crate::obstruction_engine::types::hodge_structs::L1HodgeCoreOutput;
use crate::obstruction_engine::types::solver_error::SolverError;
use crate::obstruction_engine::types::{FinitePosetGraph, Obstruction, ObstructionError, Section};

pub(crate) fn raw_l1(obstruction: &Obstruction) -> f64 {
    obstruction.delta().iter().map(|value| value.abs()).sum()
}

pub fn residual_l1(residual: &[f64]) -> f64 {
    residual.iter().map(|value| value.abs()).sum()
}

/// Compute the strict graph coboundary `B s` for a vertex potential.
pub fn coboundary_from_potential(
    topology: &FinitePosetGraph,
    section: &[f64],
) -> Result<Vec<f64>, SolverError> {
    if section.len() != topology.num_nodes() {
        return Err(SolverError::DimensionMismatch {
            expected: topology.num_nodes(),
            got: section.len(),
        });
    }
    if !section.iter().all(|value| value.is_finite()) {
        return Err(SolverError::NonFiniteInput);
    }

    compute_exact_from_potential(topology, section)
        .map_err(|e| SolverError::NumericalFailure(e.to_string()))
}

/// Residual in the affine cochain-fitting convention: `r(s) = B s - tau`.
///
/// Here `tau` is external data in `C^1(G, R)`, not part of the sheaf or
/// coboundary operator. This is the formulation used for obstruction fitting.
pub fn target_residual(
    topology: &FinitePosetGraph,
    section: &[f64],
    tau: &[f64],
) -> Result<Vec<f64>, SolverError> {
    if tau.len() != topology.num_edges() {
        return Err(SolverError::DimensionMismatch {
            expected: topology.num_edges(),
            got: tau.len(),
        });
    }
    if !tau.iter().all(|value| value.is_finite()) {
        return Err(SolverError::NonFiniteInput);
    }

    let exact = coboundary_from_potential(topology, section)?;
    Ok(exact
        .iter()
        .zip(tau.iter())
        .map(|(exact_value, target_value)| exact_value - target_value)
        .collect())
}

/// Solver-output residual convention: `h1 = tau - B s`.
///
/// The L1 norm is identical to `target_residual`, but this sign convention is
/// useful because the dual witness pairs positively with `h1` and with `tau`.
pub fn obstruction_representative(
    topology: &FinitePosetGraph,
    section: &[f64],
    tau: &[f64],
) -> Result<Vec<f64>, SolverError> {
    Ok(target_residual(topology, section, tau)?
        .into_iter()
        .map(|value| -value)
        .collect())
}

pub fn delta_l1(left: &Obstruction, right: &Obstruction) -> Result<f64, ObstructionError> {
    if left.topology() != right.topology() {
        return Err(ObstructionError::TopologyMismatch(
            "delta_l1 requires identical topology".into(),
        ));
    }

    Ok(left
        .delta()
        .iter()
        .zip(right.delta())
        .map(|(a, b)| (a - b).abs())
        .sum())
}

pub fn phi1(topology: &FinitePosetGraph, omega1: &[f64]) -> Result<f64, SolverError> {
    let hodge = solve_l1_hodge(topology, omega1)?;
    Ok(residual_l1(&hodge.delta_irr))
}

/// Canonical obstruction value for an external target 1-cochain.
///
/// Computes `min_s ||B s - tau||_1`, equivalently the L1 norm of the
/// irreducible representative of `tau` modulo exact graph coboundaries.
pub fn phi1_target(topology: &FinitePosetGraph, tau: &[f64]) -> Result<f64, SolverError> {
    phi1(topology, tau)
}

pub fn phi1_global(poset: &FinitePosetGraph, section: &Section) -> Result<f64, String> {
    let obs = obstruction_from_graph_and_section(poset, section)?;
    phi1(poset, obs.delta()).map_err(|e| e.to_string())
}

pub fn phi1_hodge(
    topology: &FinitePosetGraph,
    omega1: &[f64],
) -> Result<L1HodgeCoreOutput, SolverError> {
    solve_l1_hodge(topology, omega1)
}

pub fn phi1_target_hodge(
    topology: &FinitePosetGraph,
    tau: &[f64],
) -> Result<L1HodgeCoreOutput, SolverError> {
    solve_l1_hodge(topology, tau)
}

#[deprecated(note = "Use phi1(topology, omega1); raw obstruction norm is diagnostic only.")]
pub fn phi(_obstruction: &Obstruction) -> Result<f64, ObstructionError> {
    Err(ObstructionError::DimensionMismatch(
        "deprecated raw phi is not canonical Φ₁".into(),
    ))
}

#[deprecated(note = "Use phi1_global")]
pub fn phi_global(poset: &FinitePosetGraph, section: &Section) -> Result<f64, String> {
    phi1_global(poset, section)
}

#[deprecated(note = "Use residual_l1 for already-computed h₁, or phi1 for canonical solve.")]
pub fn l1_residual_norm(topology: &FinitePosetGraph, delta: &[f64]) -> Result<f64, SolverError> {
    phi1(topology, delta)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cycle_graph() -> FinitePosetGraph {
        FinitePosetGraph::from_pairs(&[(0, 1), (1, 2), (2, 0)])
    }

    #[test]
    fn target_residual_keeps_tau_as_external_data() {
        let graph = cycle_graph();
        let section = vec![0.0, 1.0, 3.0];
        let tau = vec![1.0, 2.0, -3.0];

        let residual = target_residual(&graph, &section, &tau).unwrap();
        let obstruction = obstruction_representative(&graph, &section, &tau).unwrap();

        assert!(residual.iter().all(|value| value.abs() < 1e-12));
        assert!(obstruction.iter().all(|value| value.abs() < 1e-12));
        assert!(phi1_target(&graph, &tau).unwrap() < 1e-8);
    }

    #[test]
    fn phi1_target_detects_cycle_obstruction() {
        let graph = cycle_graph();
        let tau = vec![1.0, 1.0, 1.0];

        let phi = phi1_target(&graph, &tau).unwrap();

        assert!(
            phi > 2.9,
            "uniform circulation on a 3-cycle should be non-exact, got {phi}"
        );
    }
}
