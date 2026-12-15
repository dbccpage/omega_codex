use crate::obstruction_engine::types::incidence_matrix::incidence_matrix;
use nalgebra::DMatrix;

/// Computes the orthogonal projection matrix onto the harmonic cycle space (im(d₀)⊥)
/// for a graph complex where ker(d₁) is assumed to be the whole space.
pub fn compute_cycle_space_projector_graph_only(
    n_nodes: usize,
    edges: &[(usize, usize)],
) -> Result<DMatrix<f64>, String> {
    if edges.is_empty() {
        return Ok(DMatrix::zeros(0, 0));
    }

    let b = incidence_matrix(n_nodes, edges).map_err(|e| e.to_string())?;

    // Compute pseudo-inverse of incidence matrix
    let b_pinv = b
        .clone()
        .pseudo_inverse(1e-10)
        .map_err(|_| "SVD failed for pseudoinverse")?;

    // Projector onto the exact forms (image of B)
    let exact_proj = b * b_pinv;
    let mut cycle_proj = DMatrix::identity(edges.len(), edges.len()) - exact_proj;

    for i in 0..edges.len() {
        for j in (i + 1)..edges.len() {
            let avg = 0.5 * (cycle_proj[(i, j)] + cycle_proj[(j, i)]);
            cycle_proj[(i, j)] = avg;
            cycle_proj[(j, i)] = avg;
        }
    }

    Ok(cycle_proj)
}
