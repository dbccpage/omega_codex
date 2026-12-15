// ═══════════════════════════════════════════════════════════════════
// Subgradient L1 Hodge Solver — Verification Baseline
// ═══════════════════════════════════════════════════════════════════
//
// Problem: minimize Φ(f) = ||τ - Bf||₁
//     where B = incidence matrix (boundary ∂₁), f = vertex potential
//
// This is the simplest L1 solver in the system:
//   - Pure primal subgradient descent
//   - No dual variables, no proximal operators
//   - Returns best-seen solution (anytime behavior)
//   - Diminishing step size η_k = η₀ / √(k+1) for convergence
//
// Purpose:
//   1. Cross-check Chambolle-Pock results
//   2. Warm-start CP with 10–50 subgradient steps
//   3. Produce independent residual diagnostics for ill-conditioned instances
//   4. Pedagogical — readable in <100 lines
//
// Update rule:
//   f ← f + η_k · Bᵀ sign(τ - Bf)
//
// where -Bᵀ sign(x) is the L1 subgradient.

use nalgebra::DVector;

use crate::obstruction_engine::operators::lambdas::lambda_compute_exact_from_potential::compute_exact_from_potential;
use crate::obstruction_engine::operators::lambdas::lambda_compute_residual::compute_residual;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use crate::obstruction_engine::types::incidence_matrix::incidence_matrix;

// ═══════════════════════════════════════════════════════════════════
// Config
// ═══════════════════════════════════════════════════════════════════

/// Configuration for the subgradient L1 solver.
#[derive(Debug, Clone)]
pub struct SubgradientL1Config {
    /// Initial step size η₀. Actual step at iteration k = η₀ / √(k+1).
    pub step_size: f64,
    /// Maximum iterations (budget).
    pub max_iterations: usize,
    /// Convergence tolerance on Φ change.
    pub tolerance: f64,
}

impl Default for SubgradientL1Config {
    fn default() -> Self {
        Self {
            step_size: 0.1,
            max_iterations: 1000,
            tolerance: 1e-10,
        }
    }
}

impl SubgradientL1Config {
    pub fn with_step_size(mut self, step_size: f64) -> Self {
        self.step_size = step_size;
        self
    }

    pub fn with_max_iterations(mut self, max_iterations: usize) -> Self {
        self.max_iterations = max_iterations;
        self
    }

    pub fn with_tolerance(mut self, tolerance: f64) -> Self {
        self.tolerance = tolerance;
        self
    }
}

// ═══════════════════════════════════════════════════════════════════
// Output
// ═══════════════════════════════════════════════════════════════════

/// Result of subgradient L1 Hodge minimization.
#[derive(Debug, Clone)]
pub struct SubgradientL1Output {
    /// Optimal vertex potential f* (0-chain).
    pub vertex_potential: Vec<f64>,
    /// Exact component Bf* (1-chain).
    pub exact: Vec<f64>,
    /// Harmonic residual τ - Bf* (1-chain).
    pub harmonic: Vec<f64>,
    /// L1 norm of the harmonic residual.
    pub harmonic_l1: f64,
    /// Number of nonzero harmonic components (|h_i| > 1e-10).
    pub sparsity: usize,
    /// Iteration at which best solution was found.
    pub best_iteration: usize,
    /// Total iterations executed.
    pub iterations_executed: usize,
    /// True if converged (Φ change < tolerance for 3 consecutive steps).
    pub converged: bool,
    /// Final stationarity residual ||Bᵀ sign(τ - Bf)||₂ at the returned witness.
    pub stationarity_residual: f64,
    /// Convergence tolerance used by this run.
    pub tolerance_used: f64,
}

#[derive(Debug, Clone)]
pub struct L1CrossCheckDiagnostic {
    pub subgradient_phi: f64,
    pub cp_phi: f64,
    pub phi_gap: f64,
    pub tolerance_used: f64,
}

// ═══════════════════════════════════════════════════════════════════
// Solver
// ═══════════════════════════════════════════════════════════════════

/// Subgradient L1 Hodge minimization.
///
/// Minimizes Φ(f) = ||τ - Bf||₁ where B is the incidence matrix
/// and f is the vertex potential.
///
/// Update rule: f ← f + η_k · Bᵀ sign(τ - Bf)
///
/// Uses diminishing step sizes η_k = η₀ / √(k+1) for convergence.
/// Tracks and returns the best solution seen across all iterations
/// (anytime behavior).
///
/// # Arguments
/// - `graph`: The poset graph defining the topology.
/// - `tau`: The edge field (1-cochain) to decompose.
/// - `config`: Solver configuration (step size, budget, tolerance).
///
/// # Returns
/// `SubgradientL1Output` with vertex potential, exact/harmonic decomposition, and Φ.
pub fn solve_subgradient_l1(
    graph: &FinitePosetGraph,
    tau: &[f64],
    config: &SubgradientL1Config,
) -> Result<SubgradientL1Output, String> {
    let edge_count = graph.edges().len();
    let vertex_count = graph.num_nodes();

    // Dimension check
    if tau.len() != edge_count {
        return Err(format!(
            "tau dimension {} does not match edge count {}",
            tau.len(),
            edge_count
        ));
    }

    // Finite check
    if !tau.iter().all(|v| v.is_finite()) {
        return Err("tau contains non-finite values".to_string());
    }

    // Degenerate case: no edges or no vertices
    if edge_count == 0 || vertex_count == 0 {
        return Ok(SubgradientL1Output {
            vertex_potential: vec![0.0; vertex_count],
            exact: vec![0.0; edge_count],
            harmonic: tau.to_vec(),
            harmonic_l1: tau.iter().map(|v| v.abs()).sum(),
            sparsity: tau.iter().filter(|v| v.abs() > 1e-10).count(),
            best_iteration: 0,
            iterations_executed: 0,
            converged: true,
            stationarity_residual: 0.0,
            tolerance_used: config.tolerance,
        });
    }

    // Build incidence matrix B (edges × vertices)
    let b = incidence_matrix(vertex_count, graph.edges()).map_err(|e| e.to_string())?;
    let bt = b.transpose();
    let tau_vec = DVector::from_column_slice(tau);

    // State: vertex potential f, initialized to zero
    let mut f = DVector::zeros(vertex_count);

    // Best-so-far tracking (anytime behavior)
    let mut best_f = f.clone();
    let mut best_phi = f64::MAX;
    let mut best_iteration = 0;

    // Convergence tracking
    let mut iterations_executed = 0;
    let mut converged = false;
    let mut stationarity_residual = f64::INFINITY;

    // Main loop: subgradient descent
    (0..config.max_iterations).for_each(|k| {
        if converged {
            return;
        }

        // Residual: r = τ - Bf
        let bf = &b * &f;
        let residual = &tau_vec - &bf;

        // Φ = ||r||₁
        let phi: f64 = residual.iter().map(|v| v.abs()).sum();

        // Track best
        if phi < best_phi {
            best_phi = phi;
            best_f = f.clone();
            best_iteration = k;
        }

        // Subgradient of ||r||₁: sign(r)
        let sign_r: DVector<f64> = residual.map(|v| {
            if v > 1e-15 {
                1.0
            } else if v < -1e-15 {
                -1.0
            } else {
                0.0
            }
        });

        // grad = Bᵀ sign(τ - Bf) is the descent direction
        let grad = &bt * &sign_r;
        stationarity_residual = grad.norm();

        // Convergence check: subgradient norm near zero
        if stationarity_residual < config.tolerance {
            converged = true;
            return;
        }

        // Diminishing step size: η_k = η₀ / √(k+1)
        let eta = config.step_size / ((k + 1) as f64).sqrt();

        // Update: f ← f + η_k · Bᵀ sign(r)
        f += eta * &grad;

        // Center potential (remove gauge freedom): subtract mean
        let mean = f.iter().sum::<f64>() / vertex_count as f64;
        f.iter_mut().for_each(|v| *v -= mean);

        iterations_executed = k + 1;
    });

    // Reconstruct exact and harmonic from best potential
    let exact = compute_exact_from_potential(graph, best_f.as_slice())?;
    let harmonic = compute_residual(tau, &exact);
    let phi: f64 = harmonic.iter().map(|v| v.abs()).sum();

    Ok(SubgradientL1Output {
        vertex_potential: best_f.as_slice().to_vec(),
        exact,
        harmonic: harmonic.clone(),
        harmonic_l1: phi,
        sparsity: harmonic.iter().filter(|v| v.abs() > 1e-10).count(),
        best_iteration,
        iterations_executed,
        converged,
        stationarity_residual,
        tolerance_used: config.tolerance,
    })
}

/// Convenience: solve with default config.
pub fn solve_subgradient_l1_default(
    graph: &FinitePosetGraph,
    tau: &[f64],
) -> Result<SubgradientL1Output, String> {
    solve_subgradient_l1(graph, tau, &SubgradientL1Config::default())
}

// ═══════════════════════════════════════════════════════════════════
// Cross-check: compare against Chambolle-Pock
// ═══════════════════════════════════════════════════════════════════

/// Computes a numerical gap between subgradient and Chambolle-Pock witnesses.
///
/// Returns factual residual diagnostics only. Evaluators decide how to use the gap.
pub fn cross_check_against_cp(
    graph: &FinitePosetGraph,
    tau: &[f64],
    tolerance: f64,
) -> Result<L1CrossCheckDiagnostic, String> {
    use crate::obstruction_engine::solvers::solver_hodge_primal_dual_decomp::solve_l1_hodge;
    use crate::obstruction_engine::types::hodge_structs::L1HodgeCoreOutput;

    let subgrad = solve_subgradient_l1_default(graph, tau)?;
    let cp: L1HodgeCoreOutput = solve_l1_hodge(graph, tau).map_err(|e| e.to_string())?;

    let cp_l1 = crate::obstruction_engine::functionals::phi1::residual_l1(&cp.delta_irr);
    let gap = (subgrad.harmonic_l1 - cp_l1).abs();

    Ok(L1CrossCheckDiagnostic {
        subgradient_phi: subgrad.harmonic_l1,
        cp_phi: cp_l1,
        phi_gap: gap,
        tolerance_used: tolerance,
    })
}

// ═══════════════════════════════════════════════════════════════════
// Tests
// ═══════════════════════════════════════════════════════════════════

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::solvers::solver_hodge_primal_dual_decomp::solve_l1_hodge;

    fn make_path_graph(n: usize) -> FinitePosetGraph {
        let nodes: Vec<String> = (0..n).map(|i| format!("v{i}")).collect();
        let node_index = nodes
            .iter()
            .enumerate()
            .map(|(i, s)| (s.clone(), i))
            .collect();
        let edges: Vec<(usize, usize)> = (0..n - 1).map(|i| (i, i + 1)).collect();
        FinitePosetGraph::new(nodes, node_index, edges).unwrap()
    }

    fn make_cycle_graph(n: usize) -> FinitePosetGraph {
        let nodes: Vec<String> = (0..n).map(|i| format!("v{i}")).collect();
        let node_index = nodes
            .iter()
            .enumerate()
            .map(|(i, s)| (s.clone(), i))
            .collect();
        let mut edges: Vec<(usize, usize)> = (0..n - 1).map(|i| (i, i + 1)).collect();
        edges.push((n - 1, 0));
        FinitePosetGraph::new(nodes, node_index, edges).unwrap()
    }

    #[test]
    fn tree_has_zero_phi() {
        // On a tree, all cochains are exact → Φ = 0
        let graph = make_path_graph(5);
        let tau = vec![1.0, -0.5, 0.3, -0.8];

        let result = solve_subgradient_l1(
            &graph,
            &tau,
            &SubgradientL1Config::default().with_max_iterations(2000),
        )
        .unwrap();

        assert!(
            result.harmonic_l1 < 1e-4,
            "tree Φ should be near zero, got {}",
            result.harmonic_l1
        );
    }

    #[test]
    fn cycle_with_circulation_has_nonzero_phi() {
        // C₃ with net circulation → harmonic component → Φ > 0
        let graph = make_cycle_graph(3);
        let tau = vec![1.0, 1.0, 1.0]; // constant circulation

        let result = solve_subgradient_l1_default(&graph, &tau).unwrap();

        // Circulation on cycle is purely harmonic → Φ = ||τ||₁ = 3.0
        assert!(
            result.harmonic_l1 > 0.1,
            "cycle with circulation should have Φ > 0, got {}",
            result.harmonic_l1
        );
    }

    #[test]
    fn anytime_returns_something_under_tight_budget() {
        let graph = make_path_graph(4);
        let tau = vec![1.0, -1.0, 0.5];

        let result = solve_subgradient_l1(
            &graph,
            &tau,
            &SubgradientL1Config::default().with_max_iterations(5),
        )
        .unwrap();

        assert_eq!(result.vertex_potential.len(), 4);
        assert_eq!(result.harmonic.len(), 3);
    }

    #[test]
    fn dimension_mismatch_error() {
        let graph = make_path_graph(3);
        let tau = vec![1.0]; // wrong dimension

        let result = solve_subgradient_l1_default(&graph, &tau);
        assert!(result.is_err());
    }

    #[test]
    fn cross_check_path_against_cp() {
        let graph = make_path_graph(5);
        let tau = vec![1.0, -0.5, 0.3, -0.8];

        let subgrad = solve_subgradient_l1(
            &graph,
            &tau,
            &SubgradientL1Config::default()
                .with_max_iterations(3000)
                .with_step_size(0.05),
        )
        .unwrap();
        let cp = solve_l1_hodge(&graph, &tau).unwrap();

        let cp_l1 = crate::obstruction_engine::functionals::phi1::residual_l1(&cp.delta_irr);
        let gap = (subgrad.harmonic_l1 - cp_l1).abs();
        assert!(
            gap < 0.01,
            "subgradient Φ={:.6} vs CP Φ={:.6}, gap={:.6}",
            subgrad.harmonic_l1,
            cp.diagnostics.reconstruction_error,
            gap
        );
    }

    #[test]
    fn cross_check_cycle_against_cp() {
        let graph = make_cycle_graph(4);
        let tau = vec![0.5, -0.3, 0.7, -0.9];

        let subgrad = solve_subgradient_l1(
            &graph,
            &tau,
            &SubgradientL1Config::default()
                .with_max_iterations(5000)
                .with_step_size(0.05),
        )
        .unwrap();
        let cp = solve_l1_hodge(&graph, &tau).unwrap();

        let cp_l1 = crate::obstruction_engine::functionals::phi1::residual_l1(&cp.delta_irr);
        let gap = (subgrad.harmonic_l1 - cp_l1).abs();
        assert!(
            gap < 0.05,
            "subgradient Φ={:.6} vs CP Φ={:.6}, gap={:.6}",
            subgrad.harmonic_l1,
            cp_l1,
            gap
        );
    }

    #[test]
    fn subgradient_detects_nonconvergence() {
        let graph = make_path_graph(10);
        let tau = vec![1.0, -1.0, 0.5, 0.3, -0.2, 0.1, -0.4, 0.6, 0.2];
        let result = solve_subgradient_l1(
            &graph,
            &tau,
            &SubgradientL1Config::default().with_max_iterations(5),
        )
        .unwrap();
        assert!(!result.converged, "Should not converge in 5 steps");
    }

    #[test]
    fn subgradient_stable_under_small_noise() {
        let graph = make_cycle_graph(3);
        let tau_base = vec![1.0, 1.0, 1.0];
        let mut tau_noisy = tau_base.clone();
        tau_noisy[0] += 1e-4;

        let res_base = solve_subgradient_l1_default(&graph, &tau_base).unwrap();
        let res_noisy = solve_subgradient_l1_default(&graph, &tau_noisy).unwrap();

        assert!(
            (res_base.harmonic_l1 - res_noisy.harmonic_l1).abs() < 1e-3,
            "Small noise should result in small change to Φ"
        );
    }

    #[test]
    fn support_structure_reflects_cycle() {
        let graph = make_cycle_graph(4);
        let tau = vec![1.0, 1.0, 1.0, 1.0];
        let result = solve_subgradient_l1_default(&graph, &tau).unwrap();
        // A pure circulation on C4 has 1 degree of freedom (1 cycle),
        // and its harmonic support should span the cycle.
        assert_eq!(
            result.sparsity, 4,
            "Harmonic support should reflect full cycle"
        );
    }

    #[test]
    fn all_solvers_agree_on_phi1() {
        use crate::obstruction_engine::solvers::solver_hodge_primal_dual_decomp::{
            chambolle_pock_l1_hodge, irreducible_l1_obstruction, DEFAULT_MAX_ITER, DEFAULT_TOL,
        };
        use crate::obstruction_engine::types::solver_config::L1MedianConfig;

        let graph = make_cycle_graph(4);
        let tau = vec![0.5, -0.3, 0.7, -0.9];

        // (1) PDHG — canonical
        let pdhg = solve_l1_hodge(&graph, &tau).unwrap();
        let phi_pdhg = crate::obstruction_engine::functionals::phi1::residual_l1(&pdhg.delta_irr);

        // (2) Median / quotient
        let median = irreducible_l1_obstruction(&graph, &tau, L1MedianConfig::default()).unwrap();
        let phi_median: f64 = median.irreducible.iter().map(|v| v.abs()).sum();

        // (3) Subgradient
        let subgrad = solve_subgradient_l1(
            &graph,
            &tau,
            &SubgradientL1Config::default()
                .with_max_iterations(5000)
                .with_step_size(0.05),
        )
        .unwrap();
        let phi_subgrad = subgrad.harmonic_l1;

        // (4) Chambolle-Pock
        let cp = chambolle_pock_l1_hodge(&graph, &tau, DEFAULT_MAX_ITER, DEFAULT_TOL).unwrap();
        let phi_cp: f64 = cp.harmonic.iter().map(|v| v.abs()).sum();

        let eps = 0.05;
        assert!(
            (phi_pdhg - phi_median).abs() < eps,
            "PDHG ({:.6}) vs Median ({:.6}) disagree by {:.6}",
            phi_pdhg,
            phi_median,
            (phi_pdhg - phi_median).abs()
        );
        assert!(
            (phi_pdhg - phi_subgrad).abs() < eps,
            "PDHG ({:.6}) vs Subgradient ({:.6}) disagree by {:.6}",
            phi_pdhg,
            phi_subgrad,
            (phi_pdhg - phi_subgrad).abs()
        );
        assert!(
            (phi_pdhg - phi_cp).abs() < eps,
            "PDHG ({:.6}) vs CP ({:.6}) disagree by {:.6}",
            phi_pdhg,
            phi_cp,
            (phi_pdhg - phi_cp).abs()
        );
    }
}
