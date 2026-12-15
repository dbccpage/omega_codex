//! Canonical density matrix normalization helpers.
//!
//! This module owns the common trace normalization step used by density
//! encoders. Encoders may build feature matrices, but normalization to a
//! trace-one density carrier must pass through this algebra boundary.

use crate::obstruction_engine::algebra::scalars::complex::C64;
use crate::obstruction_engine::types::density_matrix::DensityMatrix;

/// Normalize a square complex matrix by its real trace.
///
/// The caller is responsible for constructing a Hermitian/PSD-compatible
/// carrier. If the trace is too small to normalize reliably, the matrix is
/// returned unchanged to preserve the previous fallback behavior at call sites.
pub fn normalize_density(dim: usize, mut data: Vec<C64>) -> DensityMatrix {
    let tr: f64 = (0..dim).map(|i| data[i * dim + i].re).sum();

    if tr > 1e-30 {
        data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));
    }

    DensityMatrix { dim, data }
}
