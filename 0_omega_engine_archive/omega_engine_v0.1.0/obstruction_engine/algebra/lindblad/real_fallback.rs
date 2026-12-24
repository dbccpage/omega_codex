use super::lindblad_evolution_step_complex;
use super::operators::LindbladParams;
use crate::obstruction_engine::algebra::quip::monoidal::{CMatrix, C64};
use nalgebra::{DMatrix, SymmetricEigen};

pub type RMatrix = DMatrix<f64>;

const TRACE_NORMALIZATION_EPS: f64 = 1e-12;
const COMPLEX_COHERENCE_EPS: f64 = 1e-10;

fn psd_matrix_square_root_real(a: &RMatrix) -> RMatrix {
    let eig = SymmetricEigen::new(a.clone());
    let n = eig.eigenvalues.len();
    let mut out = RMatrix::zeros(n, n);

    for k in 0..n {
        let lambda = eig.eigenvalues[k].max(0.0).sqrt();
        let v = eig.eigenvectors.column(k);
        out += (v.clone_owned() * v.transpose()) * lambda;
    }

    out
}

fn approximate_kraus_operators(dim: usize, params: &LindbladParams) -> Vec<RMatrix> {
    let dt = params.dt;
    let mut jumps = Vec::new();

    if params.dephasing_rate > 0.0 && dim == 2 {
        let coeff = (params.dephasing_rate * dt / 2.0).sqrt();
        let mut l = RMatrix::zeros(2, 2);
        l[(0, 0)] = coeff;
        l[(1, 1)] = -coeff;
        jumps.push(l);
    }

    if params.decay_rate > 0.0 && dim > 1 {
        let coeff = (params.decay_rate * dt).sqrt();
        for k in 1..dim {
            let mut l = RMatrix::zeros(dim, dim);
            l[(k - 1, k)] = coeff;
            jumps.push(l);
        }
    }

    if params.pumping_rate > 0.0 && dim > 1 {
        let per_level = params.pumping_rate / (dim - 1) as f64;
        let coeff = (per_level * dt).sqrt();
        for k in 1..dim {
            let mut l = RMatrix::zeros(dim, dim);
            l[(k, 0)] = coeff;
            jumps.push(l);
        }
    }

    let mut accum = RMatrix::zeros(dim, dim);
    for l in &jumps {
        accum += l.transpose() * l;
    }

    let residual = RMatrix::identity(dim, dim) - accum;
    let m0 = psd_matrix_square_root_real(&residual);

    let mut out = vec![m0];
    out.extend(jumps);
    out
}

pub fn lindblad_evolution_step_real_approx(rho: &RMatrix, params: &LindbladParams) -> RMatrix {
    let dim = rho.nrows();
    assert_eq!(dim, rho.ncols(), "rho must be square");

    let kraus_ops = approximate_kraus_operators(dim, params);
    let mut evolved = RMatrix::zeros(dim, dim);

    for m in kraus_ops {
        evolved += &m * rho * m.transpose();
    }

    let tr: f64 = (0..dim).map(|i| evolved[(i, i)]).sum();
    if tr.abs() > TRACE_NORMALIZATION_EPS {
        evolved /= tr;
    }

    evolved
}

pub fn lindblad_evolution_step_real(
    rho: &RMatrix,
    params: &LindbladParams,
) -> Result<RMatrix, &'static str> {
    if params.detuning != 0.0 {
        return Err("detuning != 0 requires the complex Lindblad API");
    }

    let dim = rho.nrows();
    assert_eq!(dim, rho.ncols(), "rho must be square");

    let mut c_rho = CMatrix::zeros(dim, dim);
    for i in 0..dim {
        for j in 0..dim {
            c_rho[(i, j)] = C64::new(rho[(i, j)], 0.0);
        }
    }

    let out = lindblad_evolution_step_complex(&c_rho, params);

    let mut real_out = RMatrix::zeros(dim, dim);
    for i in 0..dim {
        for j in 0..dim {
            if out[(i, j)].im.abs() > COMPLEX_COHERENCE_EPS {
                return Err("complex coherence generated; use complex Lindblad API");
            }
            real_out[(i, j)] = out[(i, j)].re;
        }
    }

    Ok(real_out)
}
