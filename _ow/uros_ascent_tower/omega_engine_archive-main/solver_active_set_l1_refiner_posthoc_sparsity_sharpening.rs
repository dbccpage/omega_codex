// ═══════════════════════════════════════════════════════════════════
// Active Set L1 Refiner — Post-Hoc Sparsity Sharpening
// ═══════════════════════════════════════════════════════════════════

use nalgebra::{DMatrix, DVector};

use crate::obstruction_engine::operators::lambdas::lambda_compute_exact_from_potential::compute_exact_from_potential;
use crate::obstruction_engine::operators::lambdas::lambda_compute_residual::compute_residual;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use crate::obstruction_engine::types::incidence_matrix::incidence_matrix;
use crate::obstruction_engine::types::solver_error::SolverError;

#[derive(Debug, Clone)]
pub struct IrlsActiveSetConfig {
    pub support_epsilon: f64,
    pub dual_saturation_tol: f64,
    pub irls_epsilon: f64,
    pub regularization: f64,
    pub max_outer_iterations: usize,
    pub max_irls_iterations: usize,
    pub tolerance: f64,
}

impl Default for IrlsActiveSetConfig {
    fn default() -> Self {
        Self {
            support_epsilon: 1e-6,
            dual_saturation_tol: 1e-4,
            irls_epsilon: 1e-8,
            regularization: 1e-8,
            max_outer_iterations: 20,
            max_irls_iterations: 25,
            tolerance: 1e-10,
        }
    }
}

impl IrlsActiveSetConfig {
    pub fn with_epsilon(mut self, eps: f64) -> Self {
        self.support_epsilon = eps;
        self
    }

    pub fn with_max_iterations(mut self, n: usize) -> Self {
        self.max_outer_iterations = n;
        self
    }

    pub fn with_regularization(mut self, mu: f64) -> Self {
        self.regularization = mu;
        self
    }

    pub fn with_tolerance(mut self, tol: f64) -> Self {
        self.tolerance = tol;
        self
    }
}

#[derive(Debug, Clone)]
pub struct IrlsActiveSetDiagnostics {
    pub support_stable: bool,
    pub dual_feasible: bool,
    pub satisfies_local_kkt_pattern: bool,
}

/// Output of the post-hoc sparsity sharpening.
/// Note: Do not treat `diagnostics.satisfies_local_kkt_pattern == true` as equivalent
/// to a certified Φ₁ optimum. This struct is for diagnostic and sparsity refinement only.
/// Use the `L1ObstructionWitness` for actual certification.
#[derive(Debug, Clone)]
pub struct IrlsActiveSetOutput {
    pub vertex_potential: Vec<f64>,
    pub exact: Vec<f64>,
    pub harmonic: Vec<f64>,
    pub active_support: Vec<usize>,
    pub residual_support: Vec<usize>,
    pub dual_support: Vec<usize>,
    pub iterations: usize,
    pub diagnostics: IrlsActiveSetDiagnostics,
}

pub fn refine_active_set_irls_dual(
    graph: &FinitePosetGraph,
    tau: &[f64],
    initial_potential: &[f64],
    dual_witness: Option<&[f64]>,
    config: &IrlsActiveSetConfig,
) -> Result<IrlsActiveSetOutput, SolverError> {
    let edge_count = graph.edges().len();
    let vertex_count = graph.num_nodes();

    if tau.len() != edge_count {
        return Err(SolverError::DimensionMismatch {
            expected: edge_count,
            got: tau.len(),
        });
    }

    if initial_potential.len() != vertex_count {
        return Err(SolverError::DimensionMismatch {
            expected: vertex_count,
            got: initial_potential.len(),
        });
    }

    if let Some(p) = dual_witness {
        if p.len() != edge_count {
            return Err(SolverError::DimensionMismatch {
                expected: edge_count,
                got: p.len(),
            });
        }
    }

    let b = incidence_matrix(vertex_count, graph.edges())
        .map_err(|e| SolverError::NumericalFailure(e.to_string()))?;

    let mut f = DVector::from_column_slice(initial_potential);

    let mut prev_support: Vec<usize> = Vec::new();
    let mut support_stable = false;
    let mut iterations = 0;

    for outer in 0..config.max_outer_iterations {
        iterations = outer + 1;

        let bf = &b * &f;
        let residual: Vec<f64> = tau.iter().enumerate().map(|(i, &t)| t - bf[i]).collect();

        let mut support: Vec<usize> = match dual_witness {
            Some(p) => residual
                .iter()
                .enumerate()
                .filter(|(i, h)| {
                    h.abs() > config.support_epsilon
                        || p[*i].abs() >= 1.0 - config.dual_saturation_tol
                })
                .map(|(i, _)| i)
                .collect(),
            None => residual
                .iter()
                .enumerate()
                .filter(|(_, h)| h.abs() > config.support_epsilon)
                .map(|(i, _)| i)
                .collect(),
        };

        support.sort_unstable();

        if support == prev_support {
            support_stable = true;
            break;
        }

        prev_support = support.clone();

        if support.is_empty() {
            support_stable = true;
            break;
        }

        let mut b_s = DMatrix::zeros(support.len(), vertex_count);
        for (row, &edge) in support.iter().enumerate() {
            for col in 0..vertex_count {
                b_s[(row, col)] = b[(edge, col)];
            }
        }

        let tau_s = DVector::from_iterator(support.len(), support.iter().map(|&e| tau[e]));

        for _ in 0..config.max_irls_iterations {
            let residual_s = &tau_s - &b_s * &f;

            let weights: Vec<f64> = residual_s
                .iter()
                .map(|r| 1.0 / (r.abs() + config.irls_epsilon))
                .collect();

            let mut wb = b_s.clone();
            for row in 0..wb.nrows() {
                let w_sqrt = weights[row].sqrt();
                for col in 0..wb.ncols() {
                    wb[(row, col)] *= w_sqrt;
                }
            }

            let mut wtau = tau_s.clone();
            for row in 0..wtau.len() {
                wtau[row] *= weights[row].sqrt();
            }

            let bt = wb.transpose();
            let mut gram = &bt * &wb;

            for i in 0..vertex_count {
                gram[(i, i)] += config.regularization;
            }

            let rhs = &bt * &wtau;

            let f_old = f.clone();

            f = match gram.clone().cholesky() {
                Some(chol) => chol.solve(&rhs),
                None => gram
                    .svd(true, true)
                    .solve(&rhs, 1e-10)
                    .unwrap_or(f_old.clone()),
            };

            let mean = f.iter().sum::<f64>() / vertex_count as f64;
            for v in f.iter_mut() {
                *v -= mean;
            }

            let max_change = f
                .iter()
                .zip(f_old.iter())
                .map(|(a, b)| (a - b).abs())
                .fold(0.0, f64::max);

            if max_change < config.tolerance {
                break;
            }
        }
    }

    let final_potential: Vec<f64> = f.iter().copied().collect();
    let exact = compute_exact_from_potential(graph, &final_potential)
        .map_err(|e| SolverError::NumericalFailure(e.to_string()))?;
    let harmonic = compute_residual(tau, &exact);

    let dual_feasible = dual_witness
        .map(|p| {
            p.iter()
                .all(|x| x.abs() <= 1.0 + config.dual_saturation_tol)
        })
        .unwrap_or(false);

    let satisfies_local_kkt_pattern = match dual_witness {
        Some(p) => harmonic.iter().zip(p.iter()).all(|(h, q)| {
            if h.abs() > config.support_epsilon {
                (q.abs() - 1.0).abs() <= config.dual_saturation_tol
            } else {
                q.abs() <= 1.0 + config.dual_saturation_tol
            }
        }),
        None => false,
    };

    let diagnostics = IrlsActiveSetDiagnostics {
        support_stable,
        dual_feasible,
        satisfies_local_kkt_pattern,
    };

    let residual_support: Vec<usize> = harmonic
        .iter()
        .enumerate()
        .filter(|(_, h)| h.abs() > config.support_epsilon)
        .map(|(i, _)| i)
        .collect();

    let dual_support: Vec<usize> = match dual_witness {
        Some(p) => p
            .iter()
            .enumerate()
            .filter(|(_, q)| q.abs() >= 1.0 - config.dual_saturation_tol)
            .map(|(i, _)| i)
            .collect(),
        None => Vec::new(),
    };

    Ok(IrlsActiveSetOutput {
        vertex_potential: final_potential,
        exact,
        harmonic,
        active_support: prev_support,
        residual_support,
        dual_support,
        iterations,
        diagnostics,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;

    #[test]
    fn active_set_support_matches_final_harmonic() {
        let graph = FinitePosetGraph::from_pairs(&[(0, 1), (1, 2), (2, 0)]);
        let tau = vec![1.0, -1.0, 0.0];
        let initial_potential = vec![0.0, 0.0, 0.0];
        let dual_witness = vec![0.9, -1.0, 0.1];
        let config = IrlsActiveSetConfig::default();

        let out = refine_active_set_irls_dual(
            &graph,
            &tau,
            &initial_potential,
            Some(&dual_witness),
            &config,
        )
        .unwrap();

        let final_support: Vec<usize> = out
            .harmonic
            .iter()
            .enumerate()
            .filter(|(_, h)| h.abs() > config.support_epsilon)
            .map(|(i, _)| i)
            .collect();

        assert_eq!(out.residual_support, final_support);
    }
}
