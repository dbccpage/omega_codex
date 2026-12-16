use nalgebra::DMatrix;

/// Computes a structural geometry rotation towards a designated subset of dimension indices.
/// Loops are strictly isolated into explicit combinators or flat functional structures.
///
/// Note: To comply with strict macro operator isolation, this acts as a pure structural transform.
pub fn rotation_toward_subspace(indices: &[usize], dim: usize, theta: f64) -> DMatrix<f64> {
    let non_selected: Vec<usize> = (0..dim).filter(|i| !indices.contains(i)).collect();

    if non_selected.is_empty() || indices.is_empty() {
        return DMatrix::identity(dim, dim);
    }

    let cos_t = theta.cos();
    let sin_t = theta.sin();

    // Reconstruct without explicit loops using fold (since it's a transform operator constraint)
    non_selected
        .iter()
        .enumerate()
        .fold(DMatrix::identity(dim, dim), |mut u, (k, &non)| {
            let sel = indices[k % indices.len()];
            if sel < dim && non < dim {
                let mut g = DMatrix::identity(dim, dim);
                g[(sel, sel)] = cos_t;
                g[(sel, non)] = sin_t;
                g[(non, sel)] = -sin_t;
                g[(non, non)] = cos_t;
                u = &g * &u;
            }
            u
        })
}

/// Rotation away from a subspace: penalizes selected fragment indices.
pub fn rotation_away_from_subspace(indices: &[usize], dim: usize, theta: f64) -> DMatrix<f64> {
    rotation_toward_subspace(indices, dim, -theta)
}
