//! Density matrix structural operators.
//!
//! Operators may transform objects, but MUST NOT accept/reject,
//! rank, reward, or decide descent.

use crate::obstruction_engine::algebra::scalars::complex::C64;
use crate::obstruction_engine::types::density_matrix::DensityMatrix;

/// Remove one basis index and renormalize trace.
///
/// Structural operator:
///     ρ ↦ ρ'
///
/// Not an observable and not an acceptance rule.
pub fn remove_basis_index(rho: &DensityMatrix, idx: usize) -> DensityMatrix {
    let n = rho.dimension();

    assert!(idx < n, "basis index out of bounds");
    assert!(n > 1, "cannot reduce a 1x1 density matrix");

    let new_dim = n - 1;
    let mut data = vec![C64::new(0.0, 0.0); new_dim * new_dim];

    let mut ri = 0;
    for i in 0..n {
        if i == idx {
            continue;
        }

        let mut rj = 0;
        for j in 0..n {
            if j == idx {
                continue;
            }

            data[ri * new_dim + rj] = rho.get(i, j); // Proper indexing
            rj += 1;
        }

        ri += 1;
    }

    let tr: f64 = (0..new_dim).map(|i| data[i * new_dim + i].re).sum();

    if tr > 1e-30 {
        let inv = 1.0 / tr;
        for x in &mut data {
            *x = C64::new(x.re * inv, x.im * inv);
        }
    }

    DensityMatrix { dim: new_dim, data }
}
