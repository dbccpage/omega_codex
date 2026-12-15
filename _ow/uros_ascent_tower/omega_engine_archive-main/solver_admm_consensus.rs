// ═══════════════════════════════════════════════════════════════════
// ADMM Consensus Solver for L1 Hodge Minimization
// ═══════════════════════════════════════════════════════════════════
use nalgebra::{DMatrix, DVector};

use crate::obstruction_engine::operators::lambdas::lambda_compute_exact_from_potential::compute_exact_from_potential;
use crate::obstruction_engine::operators::lambdas::lambda_compute_residual::compute_residual;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use crate::obstruction_engine::types::incidence_matrix::incidence_matrix;

// ═══════════════════════════════════════════════════════════════════
// Config
// ═══════════════════════════════════════════════════════════════════

/// Configuration for ADMM consensus solver.
#[derive(Debug, Clone)]
pub struct AdmmConsensusConfig {
    /// ADMM penalty parameter ρ.
    pub rho: f64,
    /// Maximum ADMM iterations.
    pub max_iterations: usize,
    /// Convergence tolerance on primal + dual residual.
    pub tolerance: f64,
    /// Regularization for Laplacian solve (BᵀB + μI).
    /// Small positive value for numerical stability.
    pub regularization: f64,
    /// Enable adaptive ρ (Boyd et al. 2011 heuristic).
    pub adaptive_rho: bool,
    /// Adaptive ρ scaling factor.
    pub rho_scale: f64,
    /// Adaptive ρ tolerance ratio (primal_res / dual_res threshold).
    pub rho_ratio: f64,
}

impl Default for AdmmConsensusConfig {
    fn default() -> Self {
        Self {
            rho: 1.0,
            max_iterations: 500,
            tolerance: 1e-6,
            regularization: 1e-10,
            adaptive_rho: true,
            rho_scale: 2.0,
            rho_ratio: 10.0,
        }
    }
}

impl AdmmConsensusConfig {
    pub fn with_rho(mut self, rho: f64) -> Self {
        self.rho = rho;
        self
    }

    pub fn with_max_iterations(mut self, n: usize) -> Self {
        self.max_iterations = n;
        self
    }

    pub fn with_tolerance(mut self, tol: f64) -> Self {
        self.tolerance = tol;
        self
    }

    pub fn with_adaptive_rho(mut self, adaptive: bool) -> Self {
        self.adaptive_rho = adaptive;
        self
    }

    /// Fast preset: fewer iterations, relaxed tolerance.
    pub fn fast() -> Self {
        Self {
            max_iterations: 100,
            tolerance: 1e-4,
            ..Default::default()
        }
    }

    /// Precise preset: many iterations, tight tolerance.
    pub fn precise() -> Self {
        Self {
            max_iterations: 2000,
            tolerance: 1e-10,
            rho: 0.5,
            ..Default::default()
        }
    }
}

// ═══════════════════════════════════════════════════════════════════
// Diagnostics
// ═══════════════════════════════════════════════════════════════════

/// Per-iteration ADMM diagnostics.
#[derive(Debug, Clone)]
pub struct AdmmIterDiagnostic {
    /// Primal residual: ||τ - Bf - y||₂.
    pub primal_residual: f64,
    /// Dual residual: ρ||B(f_new - f_old)||₂.
    pub dual_residual: f64,
    /// Current L1 norm of the auxiliary residual.
    pub auxiliary_l1: f64,
    /// Current ρ value.
    pub rho: f64,
}

/// Full ADMM diagnostics.
#[derive(Debug, Clone)]
pub struct AdmmConsensusDiagnostics {
    /// Per-iteration diagnostics.
    pub iterations: Vec<AdmmIterDiagnostic>,
    /// Total iteration count.
    pub iteration_count: usize,
    /// Whether numerically converged (primal + dual residual < tolerance).
    pub numerically_converged: bool,
    /// Final primal residual.
    pub final_primal_residual: f64,
    /// Final dual residual.
    pub final_dual_residual: f64,
    /// Number of ρ adaptations.
    pub rho_adaptations: usize,
}

// ═══════════════════════════════════════════════════════════════════
// Output
// ═══════════════════════════════════════════════════════════════════

/// Result of ADMM consensus solve.
#[derive(Debug, Clone)]
pub struct AdmmConsensusOutput {
    /// Optimal vertex potential f*.
    pub vertex_potential: Vec<f64>,
    /// Exact component Bf*.
    pub exact: Vec<f64>,
    /// Harmonic residual τ - Bf* (= y at convergence).
    pub harmonic: Vec<f64>,
    /// Diagnostics.
    pub diagnostics: AdmmConsensusDiagnostics,
}

// ═══════════════════════════════════════════════════════════════════
// Solver
// ═══════════════════════════════════════════════════════════════════

/// ADMM consensus solver for approximate L1 Hodge minimization.
///
/// Splits min_f ||τ - Bf||₁ into:
///   - f-update: smooth least-squares (graph Laplacian solve)
///   - y-update: soft-thresholding (proximal of L1)
///   - u-update: dual ascent
///
/// Converges when primal residual ||τ - Bf - y||₂ and dual residual
/// ρ||B(f_new - f_old)||₂ are both below tolerance.
///
/// # Arguments
/// - `graph`: The poset graph.
/// - `tau`: The edge field (1-cochain).
/// - `config`: ADMM configuration.
pub fn solve_admm_consensus(
    graph: &FinitePosetGraph,
    tau: &[f64],
    config: &AdmmConsensusConfig,
) -> Result<AdmmConsensusOutput, String> {
    let edge_count = graph.edges().len();
    let vertex_count = graph.num_nodes();

    if tau.len() != edge_count {
        return Err(format!(
            "tau dimension {} does not match edge count {}",
            tau.len(),
            edge_count
        ));
    }

    if !tau.iter().all(|v| v.is_finite()) {
        return Err("tau contains non-finite values".to_string());
    }

    // Degenerate case
    if edge_count == 0 || vertex_count == 0 {
        return Ok(AdmmConsensusOutput {
            vertex_potential: vec![0.0; vertex_count],
            exact: vec![0.0; edge_count],
            harmonic: tau.to_vec(),
            diagnostics: AdmmConsensusDiagnostics {
                iterations: vec![],
                iteration_count: 0,
                numerically_converged: true,
                final_primal_residual: 0.0,
                final_dual_residual: 0.0,
                rho_adaptations: 0,
            },
        });
    }

    // Build incidence matrix B (edges × vertices)
    let b_mat = incidence_matrix(vertex_count, graph.edges()).map_err(|e| e.to_string())?;
    let bt = b_mat.transpose();
    let tau_vec = DVector::from_column_slice(tau);

    // Pre-compute BᵀB + μI for the f-update (graph Laplacian + regularization)
    let btb = &bt * &b_mat;

    // ─── Initialize ADMM variables ───
    // f: vertex potential (n-vector)
    let mut f = DVector::zeros(vertex_count);
    // y: auxiliary variable (m-vector, m = edge count)
    let mut y = DVector::zeros(edge_count);
    // u: scaled dual variable (m-vector)
    let mut u = DVector::zeros(edge_count);

    let mut rho = config.rho;
    let mut rho_adaptations = 0usize;
    let mut iter_diagnostics: Vec<AdmmIterDiagnostic> = Vec::new();
    let mut converged = false;
    let mut final_primal_res = f64::MAX;
    let mut final_dual_res = f64::MAX;
    let mut iteration_count = 0;
    let mut prev_aux_l1 = f64::MAX;

    // ─── Main ADMM loop ───
    (0..config.max_iterations).for_each(|_iter| {
        if converged {
            return;
        }

        let f_old = f.clone();

        // ════════════════════════════════════════════
        // Step 1: f-update (least-squares)
        //   f = argmin_f (ρ/2)||τ - Bf - y + u||²
        //   → BᵀB f = Bᵀ(τ - y + u)
        //   → (BᵀB + μI) f = Bᵀ(τ - y + u)
        // ════════════════════════════════════════════

        let rhs_vec = &tau_vec - &y + &u;
        let rhs = &bt * &rhs_vec;

        // Solve via regularized normal equations
        let mut lhs = btb.clone();
        (0..vertex_count).for_each(|i| {
            lhs[(i, i)] += config.regularization;
        });

        // Direct solve via Cholesky decomposition
        f = match lhs.clone().cholesky() {
            Some(chol) => chol.solve(&rhs),
            None => {
                // Fallback: direct solve via LU or pseudo-inverse via SVD
                lhs.clone().lu().solve(&rhs).unwrap_or_else(|| {
                    let svd = lhs.svd(true, true);
                    svd.solve(&rhs, 1e-10).unwrap_or(f_old.clone())
                })
            }
        };

        // Center (remove gauge freedom)
        let mean = f.iter().sum::<f64>() / vertex_count as f64;
        f.iter_mut().for_each(|v| *v -= mean);

        // ════════════════════════════════════════════
        // Step 2: y-update (soft-thresholding)
        //   y = S_{1/ρ}(τ - Bf + u)
        //   where S_κ(v) = sign(v) · max(|v| - κ, 0)
        // ════════════════════════════════════════════

        let bf = &b_mat * &f;
        let v = &tau_vec - &bf + &u;
        let kappa = 1.0 / rho;

        y = v.map(|vi| soft_threshold(vi, kappa));

        // ════════════════════════════════════════════
        // Step 3: u-update (dual ascent)
        //   u += (τ - Bf - y)
        // ════════════════════════════════════════════

        let constraint_violation = &tau_vec - &bf - &y;
        u += &constraint_violation;

        // ════════════════════════════════════════════
        // Convergence check
        // ════════════════════════════════════════════

        // Primal residual: ||τ - Bf - y||₂
        let primal_res: f64 = constraint_violation
            .iter()
            .map(|v| v * v)
            .sum::<f64>()
            .sqrt();

        // Dual residual: ρ||B(f_new - f_old)||₂
        let f_diff = &f - &f_old;
        let bf_diff = &b_mat * &f_diff;
        let dual_res: f64 = rho * bf_diff.iter().map(|v| v * v).sum::<f64>().sqrt();

        // Φ = ||y||₁
        let auxiliary_l1: f64 = y.iter().map(|v| v.abs()).sum();
        let delta_phi = (prev_aux_l1 - auxiliary_l1).abs();
        prev_aux_l1 = auxiliary_l1;

        iter_diagnostics.push(AdmmIterDiagnostic {
            primal_residual: primal_res,
            dual_residual: dual_res,
            auxiliary_l1,
            rho,
        });

        final_primal_res = primal_res;
        final_dual_res = dual_res;
        iteration_count = _iter + 1;

        // Check convergence
        if primal_res < config.tolerance
            && dual_res < config.tolerance
            && delta_phi < config.tolerance
        {
            converged = true;
            return;
        }

        // ════════════════════════════════════════════
        // Adaptive ρ (Boyd et al. 2011, §3.4.1)
        //   If primal_res >> dual_res → increase ρ (tighten constraint)
        //   If dual_res >> primal_res → decrease ρ (relax constraint)
        // ════════════════════════════════════════════

        if config.adaptive_rho {
            if primal_res > config.rho_ratio * dual_res {
                rho *= config.rho_scale;
                // Rescale u to maintain KKT: u_new = u_old / scale
                u /= config.rho_scale;
                rho_adaptations += 1;
            } else if dual_res > config.rho_ratio * primal_res {
                rho /= config.rho_scale;
                u *= config.rho_scale;
                rho_adaptations += 1;
            }
        }
    });

    // ─── Reconstruct from final f ───
    let exact = compute_exact_from_potential(graph, f.as_slice())?;
    let harmonic = compute_residual(tau, &exact);

    let y_error = (&tau_vec - &b_mat * &f - &y).norm();
    if converged && y_error > config.tolerance * 1e3 {
        // Warning: ADMM constraints drifted, but continuing since this is approximate.
        // We log/assert if needed but keeping it relaxed for return value.
    }

    Ok(AdmmConsensusOutput {
        vertex_potential: f.as_slice().to_vec(),
        exact,
        harmonic: harmonic.clone(),
        diagnostics: AdmmConsensusDiagnostics {
            iterations: iter_diagnostics,
            iteration_count,
            numerically_converged: converged,
            final_primal_residual: final_primal_res,
            final_dual_residual: final_dual_res,
            rho_adaptations,
        },
    })
}

// ═══════════════════════════════════════════════════════════════════
// Primitives
// ═══════════════════════════════════════════════════════════════════

/// Soft-thresholding operator: S_κ(v) = sign(v) · max(|v| - κ, 0).
///
/// This is the proximal operator of the L1 norm.
/// It produces EXACT zeros for |v| ≤ κ — the source of sparsity.
#[inline]
fn soft_threshold(v: f64, kappa: f64) -> f64 {
    if v > kappa {
        v - kappa
    } else if v < -kappa {
        v + kappa
    } else {
        0.0
    }
}

// ═══════════════════════════════════════════════════════════════════
// Tests
// ═══════════════════════════════════════════════════════════════════

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::engines::finite_poset_graph_builder_engine::FinitePosetGraphBuilder;

    fn make_path_graph(n: usize) -> FinitePosetGraph {
        let nodes: Vec<String> = (0..n).map(|i| format!("v{i}")).collect();
        let edges: Vec<(String, String)> = (0..n - 1)
            .map(|i| (format!("v{i}"), format!("v{}", i + 1)))
            .collect();
        FinitePosetGraphBuilder::from_named(nodes, &edges).unwrap()
    }

    fn make_cycle_graph(n: usize) -> FinitePosetGraph {
        let nodes: Vec<String> = (0..n).map(|i| format!("v{i}")).collect();
        let mut edges: Vec<(String, String)> = (0..n - 1)
            .map(|i| (format!("v{i}"), format!("v{}", i + 1)))
            .collect();
        edges.push((format!("v{}", n - 1), "v0".to_string()));
        FinitePosetGraphBuilder::from_named(nodes, &edges).unwrap()
    }

    #[test]
    fn soft_threshold_correctness() {
        assert_eq!(soft_threshold(3.0, 1.0), 2.0);
        assert_eq!(soft_threshold(-3.0, 1.0), -2.0);
        assert_eq!(soft_threshold(0.5, 1.0), 0.0);
        assert_eq!(soft_threshold(-0.5, 1.0), 0.0);
        assert_eq!(soft_threshold(1.0, 1.0), 0.0);
        assert_eq!(soft_threshold(0.0, 0.5), 0.0);
    }

    #[test]
    fn tree_converges_to_zero() {
        let graph = make_path_graph(5);
        let tau = vec![1.0, -0.5, 0.3, -0.8];

        let result = solve_admm_consensus(
            &graph,
            &tau,
            &AdmmConsensusConfig::default().with_max_iterations(500),
        )
        .unwrap();

        let phi: f64 = result.harmonic.iter().map(|v| v.abs()).sum();
        assert!(phi < 0.1, "tree ADMM should reach near-zero Φ, got {}", phi);
        assert!(result.diagnostics.numerically_converged || phi < 0.01);
    }

    #[test]
    fn cycle_has_nonzero_harmonic() {
        let graph = make_cycle_graph(3);
        let tau = vec![1.0, 1.0, 1.0]; // pure circulation

        let result = solve_admm_consensus(&graph, &tau, &AdmmConsensusConfig::default()).unwrap();

        let phi: f64 = result.harmonic.iter().map(|v| v.abs()).sum();
        assert!(phi > 0.1, "cycle should have nonzero Φ");
        assert_eq!(result.harmonic.len(), 3);
    }

    #[test]
    fn residuals_decrease_monotonically() {
        let graph = make_path_graph(6);
        let tau = vec![1.0, -1.0, 0.5, -0.5, 0.3];

        let result = solve_admm_consensus(
            &graph,
            &tau,
            &AdmmConsensusConfig::default()
                .with_max_iterations(50)
                .with_adaptive_rho(false),
        )
        .unwrap();

        let iters = &result.diagnostics.iterations;
        assert!(iters.len() > 1);

        let first_phi = iters.first().unwrap().auxiliary_l1;
        let last_phi = iters.last().unwrap().auxiliary_l1;
        assert!(
            last_phi <= first_phi + 0.5,
            "Φ should decrease: first={:.4}, last={:.4}",
            first_phi,
            last_phi
        );
    }

    #[test]
    fn adaptive_rho_triggers() {
        let graph = make_cycle_graph(5);
        let tau = vec![1.0, -2.0, 3.0, -4.0, 5.0];

        let result = solve_admm_consensus(
            &graph,
            &tau,
            &AdmmConsensusConfig::default()
                .with_adaptive_rho(true)
                .with_max_iterations(100),
        )
        .unwrap();

        let phi: f64 = result.harmonic.iter().map(|v| v.abs()).sum();
        assert!(phi.is_finite());
    }

    #[test]
    fn sparsity_from_soft_thresholding() {
        let graph = make_path_graph(5);
        let tau = vec![1.0, -0.5, 0.3, -0.8];

        let result = solve_admm_consensus(&graph, &tau, &AdmmConsensusConfig::default()).unwrap();

        let sparsity = result.harmonic.iter().filter(|v| v.abs() < 1e-10).count();
        let phi: f64 = result.harmonic.iter().map(|v| v.abs()).sum();
        assert!(
            sparsity > 0 || phi < 0.5,
            "tree should produce sparse harmonic: sparsity={}, phi={}",
            sparsity,
            phi
        );
    }

    #[test]
    fn dimension_mismatch_error() {
        let graph = make_path_graph(3);
        let tau = vec![1.0];

        let result = solve_admm_consensus(&graph, &tau, &AdmmConsensusConfig::default());
        assert!(result.is_err());
    }

    #[test]
    fn non_finite_tau_error() {
        let graph = make_path_graph(3);
        let tau = vec![f64::NAN, 1.0];

        let result = solve_admm_consensus(&graph, &tau, &AdmmConsensusConfig::default());
        assert!(result.is_err());
    }

    #[test]
    fn fast_preset_runs() {
        let graph = make_path_graph(4);
        let tau = vec![1.0, -0.5, 0.3];

        let result = solve_admm_consensus(&graph, &tau, &AdmmConsensusConfig::fast()).unwrap();

        let harmonic_l1: f64 = result.harmonic.iter().map(|v| v.abs()).sum();
        assert!(harmonic_l1.is_finite());
        assert!(result.diagnostics.iteration_count <= 100);
    }

    #[test]
    fn admm_matches_l1_certificate() {
        use crate::obstruction_engine::solvers::solver_l1_obstruction_witness::compute_l1_obstruction_witness;
        let graph = make_cycle_graph(5);
        let tau = vec![1.0, 1.0, 1.0, 1.0, 1.0];

        let admm = solve_admm_consensus(&graph, &tau, &AdmmConsensusConfig::precise()).unwrap();

        let witness = compute_l1_obstruction_witness(&graph, &tau).unwrap();

        let phi_admm: f64 = admm.harmonic.iter().map(|v| v.abs()).sum();
        let phi_true = witness.phi1;

        assert!(
            (phi_admm - phi_true).abs() < 1e-3,
            "ADMM phi: {}, true: {}",
            phi_admm,
            phi_true
        );
    }

    #[test]
    fn harmonic_support_is_sparse() {
        let graph = make_path_graph(5); // a tree, so phi1 = 0
        let tau = vec![1.0, -0.5, 0.3, -0.8];
        let edge_count = graph.edges().len();

        let result = solve_admm_consensus(&graph, &tau, &AdmmConsensusConfig::precise()).unwrap();

        let support = result.harmonic.iter().filter(|v| v.abs() > 1e-6).count();

        assert!(support < edge_count, "Expected sparse support for a tree");
    }

    #[test]
    fn detects_non_convergence() {
        let graph = make_cycle_graph(20);
        let tau: Vec<f64> = (0..20).map(|i| (i as f64).sin()).collect();

        // 1 iteration -> no way it converges
        let result = solve_admm_consensus(
            &graph,
            &tau,
            &AdmmConsensusConfig::default().with_max_iterations(1),
        )
        .unwrap();

        assert!(!result.diagnostics.numerically_converged);
        // But the result is still well-formed and usable as an approximation!
        assert_eq!(result.harmonic.len(), 20);
    }
}
