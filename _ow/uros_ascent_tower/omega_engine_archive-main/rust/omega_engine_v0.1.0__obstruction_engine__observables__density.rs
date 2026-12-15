//! Density matrix observables.
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - reward
//! - search heuristics
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

use crate::obstruction_engine::algebra::homological::graded_element::Parity;
use crate::obstruction_engine::types::density_matrix::DensityMatrix;

pub fn von_neumann_entropy_observable(dm: &DensityMatrix) -> f64 {
    dm.von_neumann_entropy()
}

pub fn purity_observable(dm: &DensityMatrix) -> f64 {
    dm.purity()
}

pub fn trace_observable(dm: &DensityMatrix) -> f64 {
    dm.trace()
}

pub fn fidelity_observable(dm: &DensityMatrix, other: &DensityMatrix) -> Result<f64, String> {
    if dm.dimension() != other.dimension() {
        return Err("dimension mismatch".into());
    }

    let n = dm.dimension();
    let mat_a = nalgebra::DMatrix::from_fn(n, n, |i, j| dm.get(i, j).re);
    let mat_b = nalgebra::DMatrix::from_fn(n, n, |i, j| other.get(i, j).re);

    let eig_a = nalgebra::SymmetricEigen::new(mat_a);
    let mut sqrt_rho = nalgebra::DMatrix::zeros(n, n);
    for i in 0..n {
        let lam = eig_a.eigenvalues[i];
        if lam > 1e-12 {
            let v = eig_a.eigenvectors.column(i);
            sqrt_rho += lam.sqrt() * v * v.transpose();
        }
    }

    let product = &sqrt_rho * &mat_b * &sqrt_rho;
    let eig_prod = nalgebra::SymmetricEigen::new(product);

    let trace_sqrt: f64 = eig_prod
        .eigenvalues
        .iter()
        .map(|&lam| if lam > 1e-12 { lam.sqrt() } else { 0.0 })
        .sum();

    Ok(trace_sqrt * trace_sqrt)
}

pub fn classical_projection_observable(dm: &DensityMatrix) -> Vec<f64> {
    (0..dm.dimension()).map(|i| dm.get(i, i).re).collect()
}

pub fn supertrace_observable(dm: &DensityMatrix, grading: &[Parity]) -> Result<f64, String> {
    if grading.len() != dm.dimension() {
        return Err("dimension mismatch".into());
    }

    let mut strace = 0.0;

    for (i, p) in grading.iter().enumerate() {
        let val = dm.get(i, i).re;

        match p {
            Parity::Even => strace += val,
            Parity::Odd => strace -= val,
        }
    }

    Ok(strace)
}
