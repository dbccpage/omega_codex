use nalgebra::DVector;

use crate::obstruction_engine::operators::lambdas::lambda_compute_exact_from_potential::compute_exact_from_potential;
use crate::obstruction_engine::operators::lambdas::lambda_compute_residual::compute_residual;
use crate::obstruction_engine::operators::reducers::reducer_clip_dual::clip_dual;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use crate::obstruction_engine::types::incidence_matrix::incidence_matrix;

use crate::obstruction_engine::observables::hodge_diagnostics::CoreDiagnostics;
use crate::obstruction_engine::types::hodge_structs::{
    HarmonicDecomposition, L1HodgeCoreOutput, QuotientDecomposition, Topology,
};
use crate::obstruction_engine::types::solver_config::L1MedianConfig;
use crate::obstruction_engine::types::solver_error::SolverError;

pub const DEFAULT_MAX_ITER: usize = 8000;
pub const DEFAULT_TOL: f64 = 1e-10;
pub const PHI_EPS: f64 = 1e-8;

/// Computes the quotient decomposition of a 1-cochain on a graph or independent edge set.
///
/// Returns an `Exact + Irreducible` decomposition where:
/// - `exact` ∈ im(d), i.e., exact (gradient) component
/// - `irreducible` ≈ L1-minimal representative modulo exact forms
///
/// For independent edges (no vertices), returns zero exact part.
pub fn quotient_decomposition(
    topology: &Topology,
    delta: &[f64],
) -> Result<QuotientDecomposition, SolverError> {
    if delta.len() != topology.num_edges() {
        return Err(SolverError::DimensionMismatch {
            expected: topology.num_edges(),
            got: delta.len(),
        });
    }
    if !delta.iter().all(|value| value.is_finite()) {
        return Err(SolverError::NonFiniteInput);
    }

    match topology {
        Topology::Independent { .. } => Ok(QuotientDecomposition {
            exact: vec![0.0; delta.len()],
            irreducible: delta.to_vec(),
            vertex_potential: vec![],
        }),
        Topology::Graph(graph) => {
            irreducible_l1_obstruction(graph, delta, L1MedianConfig::default())
        }
    }
}

pub fn irreducible_representative(
    topology: &Topology,
    delta: &[f64],
) -> Result<Vec<f64>, SolverError> {
    Ok(quotient_decomposition(topology, delta)?.irreducible)
}

pub fn irreducible_l1_obstruction(
    graph: &FinitePosetGraph,
    tau: &[f64],
    config: L1MedianConfig,
) -> Result<QuotientDecomposition, SolverError> {
    let b = incidence_matrix(graph.num_nodes(), graph.edges())
        .map_err(|e| SolverError::NumericalFailure(e.to_string()))?;
    let n_edges = b.nrows();
    let n_verts = b.ncols();

    if tau.len() != n_edges {
        return Err(SolverError::DimensionMismatch {
            expected: n_edges,
            got: tau.len(),
        });
    }

    if n_edges == 0 || n_verts == 0 {
        return Ok(QuotientDecomposition {
            exact: vec![0.0; tau.len()],
            irreducible: tau.to_vec(),
            vertex_potential: vec![],
        });
    }

    let mut potential = vec![0.0f64; n_verts];
    let mut adjacency: Vec<Vec<(usize, f64, usize)>> = vec![Vec::new(); n_verts];

    // O(E) sparse topology construction
    for (edge_index, &(left_vertex, right_vertex)) in graph.edges().iter().enumerate() {
        let left_val = b[(edge_index, left_vertex)];
        let right_val = b[(edge_index, right_vertex)];
        if left_val.abs() > 1e-15 && right_val.abs() > 1e-15 {
            adjacency[left_vertex].push((edge_index, left_val, right_vertex));
            adjacency[right_vertex].push((edge_index, right_val, left_vertex));
        }
    }

    for _ in 0..config.max_iter {
        let mut changed = false;
        for vertex in 0..n_verts {
            let mut candidates = Vec::new();
            for &(edge_index, b_ev, other_vertex) in &adjacency[vertex] {
                let other_value = b[(edge_index, other_vertex)];
                let partial = tau[edge_index] - other_value * potential[other_vertex];
                candidates.push(partial / b_ev);
            }
            if candidates.is_empty() {
                continue;
            }
            candidates.sort_by(|left, right| {
                left.partial_cmp(right).unwrap_or(std::cmp::Ordering::Equal)
            });
            let mid = candidates.len() / 2;
            let median = if candidates.len() % 2 == 0 {
                (candidates[mid - 1] + candidates[mid]) * 0.5
            } else {
                candidates[mid]
            };
            if (median - potential[vertex]).abs() > config.tol {
                potential[vertex] = median;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mean = potential.iter().sum::<f64>() / n_verts as f64;
    for v in &mut potential {
        *v -= mean;
    }

    let exact: Vec<f64> = (&b * DVector::from_column_slice(&potential))
        .iter()
        .copied()
        .collect();
    let irreducible: Vec<f64> = tau
        .iter()
        .zip(exact.iter())
        .map(|(total, exact_value)| total - exact_value)
        .collect();

    Ok(QuotientDecomposition {
        exact,
        irreducible: irreducible.clone(),
        vertex_potential: potential,
    })
}

pub fn chambolle_pock_l1_hodge(
    graph: &FinitePosetGraph,
    tau: &[f64],
    max_iter: usize,
    tol: f64,
) -> Result<HarmonicDecomposition, SolverError> {
    let b = incidence_matrix(graph.num_nodes(), graph.edges())
        .map_err(|e| SolverError::NumericalFailure(e.to_string()))?;
    let n_edges = b.nrows();
    let n_verts = b.ncols();

    if tau.len() != n_edges {
        return Err(SolverError::DimensionMismatch {
            expected: n_edges,
            got: tau.len(),
        });
    }

    if n_edges == 0 || n_verts == 0 {
        let harmonic = tau.to_vec();
        return Ok(HarmonicDecomposition {
            exact: vec![0.0; tau.len()],
            harmonic,
            vertex_potential: vec![],
        });
    }

    let svd = b.clone().svd(false, false);
    let norm = svd.singular_values.iter().copied().fold(0.0f64, f64::max);
    let step = if norm > 1e-15 { 0.99 / norm } else { 1.0 };
    let b_t = b.transpose();

    let mut primal = DVector::zeros(n_verts);
    let mut primal_bar = DVector::zeros(n_verts);
    let mut dual = DVector::zeros(n_edges);
    let tau_vec = DVector::from_column_slice(tau);

    for _ in 0..max_iter {
        let b_primal_bar = &b * &primal_bar;
        let pre_clip = &dual + step * (&b_primal_bar - &tau_vec);
        let dual_prev = dual.clone();
        dual = DVector::from_vec(clip_dual(pre_clip.as_slice(), -1.0, 1.0));

        let primal_old = primal.clone();
        let bt_dual = &b_t * &dual;
        primal = &primal - step * bt_dual;
        primal_bar = 2.0 * &primal - &primal_old;

        let max_primal_change = (&primal - &primal_old).norm();
        let max_dual_change = (&dual - &dual_prev).norm();
        if max_primal_change < tol && max_dual_change < tol {
            break;
        }
    }

    let mean = primal.sum() / n_verts as f64;
    for v in primal.iter_mut() {
        *v -= mean;
    }
    let primal_vec: Vec<f64> = primal.iter().cloned().collect();

    let exact = compute_exact_from_potential(graph, &primal_vec)
        .map_err(|e| SolverError::NumericalFailure(e.to_string()))?;
    let harmonic = compute_residual(tau, &exact);

    let projected =
        irreducible_l1_obstruction(graph, &harmonic, L1MedianConfig::default())?.irreducible;

    Ok(HarmonicDecomposition {
        exact,
        harmonic: projected,
        vertex_potential: primal_vec,
    })
}

pub fn solve_l1_hodge_primal_dual(
    topology: &FinitePosetGraph,
    tau: &[f64],
    max_iter: usize,
    tol: f64,
) -> Result<L1HodgeCoreOutput, SolverError> {
    if tau.len() != topology.edges.len() {
        return Err(SolverError::DimensionMismatch {
            expected: topology.edges().len(),
            got: tau.len(),
        });
    }
    if !tau.iter().all(|value| value.is_finite()) {
        return Err(SolverError::NonFiniteInput);
    }

    let edge_count = topology.edges().len();
    let vertex_count = topology.num_nodes();
    if edge_count == 0 || vertex_count == 0 {
        return Ok(L1HodgeCoreOutput {
            f_star: vec![0.0; vertex_count],
            delta_exact: vec![0.0; edge_count],
            delta_irr: tau.to_vec(),
            dual_witness: tau.iter().map(|value| value.signum()).collect(),
            diagnostics: CoreDiagnostics {
                reconstruction_error: 0.0,
                dual_stationary: true,
                box_feasible: true,
                kkt_like: true,
                iterations_executed: 0,
                numerically_converged: true,
            },
        });
    }

    let b_res = crate::obstruction_engine::types::incidence_matrix::incidence_matrix(
        topology.num_nodes(),
        topology.edges(),
    );
    let b = b_res.map_err(|e| SolverError::NumericalFailure(e.to_string()))?;
    let bt = b.transpose();
    let svd = b.clone().svd(false, false);
    let operator_norm = svd.singular_values.iter().copied().fold(0.0_f64, f64::max);
    let step = if operator_norm > 1e-15 {
        0.99 / operator_norm
    } else {
        1.0
    };

    let sigma = step;
    let primal_step = step;

    debug_assert!(
        operator_norm < 1e-15 || primal_step * sigma * operator_norm * operator_norm < 1.0,
        "PDHG safety threshold violated"
    );

    let mut f = DVector::zeros(vertex_count);
    let mut f_bar = DVector::zeros(vertex_count);
    let mut p = DVector::zeros(edge_count);
    let tau_vec = DVector::from_column_slice(tau);

    let mut iterations_executed = max_iter;
    let mut convergence_flag = false;

    for iter in 0..max_iter {
        let bf_bar = &b * &f_bar;
        let pre_clip = &p + sigma * (&bf_bar - &tau_vec);
        let p_prev = p.clone();
        p = DVector::from_vec(clip_dual(pre_clip.as_slice(), -1.0, 1.0));

        let f_prev = f.clone();
        let bt_p = &bt * &p;
        f = &f - primal_step * &bt_p;

        let mean = f.sum() / vertex_count as f64;
        for value in f.iter_mut() {
            *value -= mean;
        }

        f_bar = 2.0 * &f - &f_prev;

        let max_f_change = (&f - &f_prev).norm();
        let max_p_change = (&p - &p_prev).norm();
        let divergence = bt_p.norm();
        if max_f_change < tol && max_p_change < tol && divergence < tol {
            iterations_executed = iter + 1;
            convergence_flag = true;
            break;
        }
    }

    let f_vec: Vec<f64> = f.iter().cloned().collect();
    let p_vec: Vec<f64> = p.iter().cloned().collect();

    let exact = compute_exact_from_potential(topology, &f_vec)
        .map_err(|e| SolverError::NumericalFailure(e.to_string()))?;
    let residual = compute_residual(tau, &exact);

    let reconstruction_error = residual
        .iter()
        .zip(tau.iter().zip(exact.iter()))
        .map(|(residual_e, (tau_e, exact_e))| (tau_e - (exact_e + residual_e)).abs())
        .fold(0.0_f64, f64::max);

    let bt_p = &bt * &p;
    let btp_inf = bt_p.norm();
    let p_inf = p.iter().fold(0.0_f64, |acc, value| acc.max(value.abs()));

    let mut kkt_like = true;
    for i in 0..edge_count {
        if residual[i].abs() > 1e-8 {
            // At optimality, p converges to -sign(residual) in this formulation.
            // KKT complementarity: p[i] ≈ -sign(residual[i])
            if (p_vec[i] + residual[i].signum()).abs() > 1e-4 {
                kkt_like = false;
                break;
            }
        }
    }

    Ok(L1HodgeCoreOutput {
        f_star: f_vec,
        delta_exact: exact,
        delta_irr: residual,
        // Negate p to match standard LP dual convention: ⟨φ,h₁⟩ = Φ₁ > 0.
        // The PDHG formulation produces p ≈ -sign(h₁), so -p ≈ sign(h₁).
        dual_witness: p_vec.iter().map(|v| -v).collect(),
        diagnostics: CoreDiagnostics {
            reconstruction_error,
            dual_stationary: btp_inf <= tol,
            box_feasible: p_inf <= 1.0 + tol,
            kkt_like,
            iterations_executed,
            numerically_converged: convergence_flag,
        },
    })
}

pub fn solve_l1_hodge(
    topology: &FinitePosetGraph,
    delta: &[f64],
) -> Result<L1HodgeCoreOutput, SolverError> {
    solve_l1_hodge_primal_dual(topology, delta, DEFAULT_MAX_ITER, DEFAULT_TOL)
}
