use crate::obstruction_engine::types::lanczos_types::{LanczosConfig, LanczosResult};
use nalgebra::{DMatrix, DVector};

const GOLDEN_RATIO_SEED: f64 = 1.618033988749895;

pub fn lanczos(
    a: &DMatrix<f64>,
    k: usize,
    compute_vectors: bool,
    config: &LanczosConfig,
) -> Result<LanczosResult, String> {
    let n = a.nrows();
    if n != a.ncols() {
        return Err("lanczos requires a square matrix".to_string());
    }
    if !a.iter().all(|value| value.is_finite()) {
        return Err("lanczos input contains non-finite values".to_string());
    }
    let asymmetry_residual = (a - a.transpose()).amax();
    if asymmetry_residual > config.asymmetry_tolerance {
        return Err(format!(
            "lanczos requires a symmetric matrix: asymmetry residual {asymmetry_residual:e} exceeds tolerance {:e}",
            config.asymmetry_tolerance
        ));
    }
    let k = k.min(n);

    if k == 0 {
        return Ok(LanczosResult {
            eigenvalues: vec![],
            eigenvectors: if compute_vectors {
                Some(DMatrix::zeros(n, 0))
            } else {
                None
            },
            iterations: 0,
            residuals: vec![],
            max_residual: 0.0,
            tolerance_used: config.invariant_subspace_tolerance,
            converged: true,
        });
    }

    let mut alpha = vec![0.0f64; k];
    let mut beta = vec![0.0f64; k];
    let mut q_vecs: Vec<DVector<f64>> = Vec::with_capacity(k);

    let mut q = DVector::from_fn(n, |i, _| {
        let x = (i as f64 + 1.0) * GOLDEN_RATIO_SEED;
        x.fract() - 0.5
    });

    let q_norm = q.norm();
    if q_norm > config.zero_tolerance {
        q /= q_norm;
    } else {
        return Err("lanczos deterministic seed has zero norm".to_string());
    }

    let mut q_prev = DVector::zeros(n);
    let mut w = DVector::zeros(n);
    let mut actual_k = k;

    for j in 0..k {
        q_vecs.push(q.clone());

        w.gemv(1.0, a, &q, 0.0);
        alpha[j] = q.dot(&w);

        w -= &q * alpha[j];
        if j > 0 {
            w -= &q_prev * beta[j - 1];
        }

        for qi in &q_vecs {
            let overlap = qi.dot(&w);
            w -= qi * overlap;
        }

        beta[j] = w.norm();

        if beta[j] < config.invariant_subspace_tolerance {
            actual_k = j + 1;
            break;
        }

        q_prev.copy_from(&q);
        q.copy_from(&w);
        q /= beta[j];
    }

    let mut t_mat = DMatrix::zeros(actual_k, actual_k);
    for i in 0..actual_k {
        t_mat[(i, i)] = alpha[i];
        if i + 1 < actual_k {
            t_mat[(i, i + 1)] = beta[i];
            t_mat[(i + 1, i)] = beta[i];
        }
    }

    let eig = nalgebra::SymmetricEigen::new(t_mat);

    let mut indexed: Vec<(usize, f64)> = eig
        .eigenvalues
        .iter()
        .enumerate()
        .map(|(i, &v)| (i, v))
        .collect();
    indexed.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap());

    let eigenvalues: Vec<f64> = indexed.iter().map(|(_, v)| *v).collect();

    let residuals: Vec<f64> = if actual_k > 0 {
        let last_beta = if actual_k <= k {
            beta[actual_k.saturating_sub(1)]
        } else {
            0.0
        };
        indexed
            .iter()
            .map(|&(orig_idx, _)| {
                let last_component = eig.eigenvectors[(actual_k - 1, orig_idx)].abs();
                last_beta * last_component
            })
            .collect()
    } else {
        vec![]
    };
    let max_residual = residuals.iter().copied().fold(0.0, f64::max);
    let converged = actual_k < k || max_residual <= config.invariant_subspace_tolerance;

    let eigenvectors = if compute_vectors {
        let mut q_mat = DMatrix::zeros(n, actual_k);
        for (col, qv) in q_vecs.iter().enumerate() {
            q_mat.set_column(col, qv);
        }

        let mut vectors = DMatrix::zeros(n, actual_k);
        for (new_col, &(orig_col, _)) in indexed.iter().enumerate() {
            let s_col = eig.eigenvectors.column(orig_col);
            let ritz_vec = &q_mat * s_col;
            vectors.set_column(new_col, &ritz_vec);
        }
        Some(vectors)
    } else {
        None
    };

    Ok(LanczosResult {
        eigenvalues,
        eigenvectors,
        iterations: actual_k,
        residuals,
        max_residual,
        tolerance_used: config.invariant_subspace_tolerance,
        converged,
    })
}

#[derive(Debug, Clone)]
pub struct PowerIterationResult {
    pub eigenvalue: f64,
    pub eigenvector: DVector<f64>,
    pub iterations: usize,
    pub residual: f64,
    pub tolerance_used: f64,
    pub converged: bool,
}

pub fn power_iteration(
    a: &DMatrix<f64>,
    max_iters: usize,
    tol: f64,
    config: &LanczosConfig,
) -> Result<PowerIterationResult, String> {
    let n = a.nrows();
    if n != a.ncols() {
        return Err("power iteration requires a square matrix".to_string());
    }
    if !a.iter().all(|value| value.is_finite()) {
        return Err("power iteration input contains non-finite values".to_string());
    }
    let mut v = DVector::from_fn(n, |i, _| {
        let x = (i as f64 + 1.0) * GOLDEN_RATIO_SEED;
        x.fract() - 0.5
    });
    let v_norm = v.norm();
    if v_norm > config.zero_tolerance {
        v /= v_norm;
    } else {
        return Err("power iteration deterministic seed has zero norm".to_string());
    }

    let mut lambda = 0.0;
    let mut iterations = 0;
    let mut converged = false;

    for _ in 0..max_iters {
        let w = a * &v;
        let new_lambda = v.dot(&w);

        let w_norm = w.norm();
        if w_norm > config.zero_tolerance {
            v = w / w_norm;
        }

        if (new_lambda - lambda).abs() < tol {
            lambda = new_lambda;
            converged = true;
            iterations += 1;
            break;
        }
        lambda = new_lambda;
        iterations += 1;
    }

    let residual = (a * &v - lambda * &v).norm();

    Ok(PowerIterationResult {
        eigenvalue: lambda,
        eigenvector: v,
        iterations,
        residual,
        tolerance_used: tol,
        converged,
    })
}
