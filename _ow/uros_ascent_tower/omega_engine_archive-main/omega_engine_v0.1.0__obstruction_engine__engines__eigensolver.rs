//! # Jacobi-style Eigensolver (shim over nalgebra)
//!
//! Provides `jacobi_eigenvalues` and `jacobi_eigen_full` for complex Hermitian
//! matrices stored as `Vec<C64>` in row-major order.
//!
//! The actual decomposition uses nalgebra's `SymmetricEigen` on the real part
//! (valid for density matrices from real feature maps and graph Laplacians).

use crate::obstruction_engine::algebra::scalars::complex::C64;

/// Eigenvalues of a Hermitian matrix (real parts only), sorted descending.
///
/// `data` is row-major `dim × dim` complex. We extract the real part and
/// use nalgebra's symmetric eigendecomposition.
pub fn jacobi_eigenvalues(data: &mut [C64], dim: usize) -> Vec<f64> {
    debug_assert!(
        data.iter().all(|z| z.im.abs() < 1e-12),
        "jacobi shim expects effectively real Hermitian input"
    );
    let mat = nalgebra::DMatrix::from_fn(dim, dim, |i, j| data[i * dim + j].re);
    let eig = nalgebra::SymmetricEigen::new(mat);
    let mut vals: Vec<f64> = eig.eigenvalues.iter().copied().collect();
    vals.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));
    vals
}

/// Full eigendecomposition: (eigenvalues_desc, eigenvectors_col_major).
///
/// Returns `(eigenvalues, eigenvectors)` where `eigenvectors[col * dim + row]`
/// is the row-th component of the col-th eigenvector, sorted by descending
/// eigenvalue.
pub fn jacobi_eigen_full(data: &mut [C64], dim: usize) -> (Vec<f64>, Vec<C64>) {
    debug_assert!(
        data.iter().all(|z| z.im.abs() < 1e-12),
        "jacobi shim expects effectively real Hermitian input"
    );
    let mat = nalgebra::DMatrix::from_fn(dim, dim, |i, j| data[i * dim + j].re);
    let eig = nalgebra::SymmetricEigen::new(mat);

    // Sort indices by descending eigenvalue
    let mut indices: Vec<usize> = (0..dim).collect();
    indices.sort_by(|&a, &b| {
        eig.eigenvalues[b]
            .partial_cmp(&eig.eigenvalues[a])
            .unwrap_or(std::cmp::Ordering::Equal)
    });

    let vals: Vec<f64> = indices.iter().map(|&i| eig.eigenvalues[i]).collect();

    // Eigenvectors as column-major: vecs[row * dim + col_sorted_idx]
    // nalgebra stores eigenvectors as columns: eig.eigenvectors[(row, col)]
    let mut vecs = vec![C64::ZERO; dim * dim];
    for (sorted_col, &orig_col) in indices.iter().enumerate() {
        for row in 0..dim {
            vecs[row * dim + sorted_col] = C64::real(eig.eigenvectors[(row, orig_col)]);
        }
    }

    (vals, vecs)
}
