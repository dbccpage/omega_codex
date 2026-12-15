use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use crate::obstruction_engine::types::incidence_matrix::incidence_matrix;
use nalgebra::DVector;

/// L2 (least-squares) harmonic projection.
///
/// Given an edge-defect field δ on a graph, computes the orthogonal projection
/// of δ into ker(B^T) — the cycle space — by solving the normal equations
/// B^T B f* = B^T δ via SVD, then returning δ - B f*.
///
/// This is the L2 complement to the L1 Chambolle-Pock solver:
/// - L1 minimizes ||δ - Bf||₁ (sparse, localized harmonic)
/// - L2 minimizes ||δ - Bf||₂ (smooth, globally optimal projection)
pub fn solve_l2_harmonic_projection(
    topology: &FinitePosetGraph,
    delta: &[f64],
) -> Result<Vec<f64>, String> {
    if delta.len() != topology.edges().len() {
        return Err(format!(
            "defect field has length {}, expected {}",
            delta.len(),
            topology.edges().len()
        ));
    }

    if topology.num_nodes() == 0 || topology.edges().is_empty() {
        return Ok(delta.to_vec());
    }

    let b = incidence_matrix(topology.num_nodes(), topology.edges()).map_err(|e| e.to_string())?;
    let btb = b.transpose() * &b;
    let rhs = b.transpose() * DVector::from_column_slice(delta);
    let svd = btb.svd(true, true);
    let f_star = svd
        .solve(&rhs, 1e-12)
        .map_err(|error| format!("failed to solve least-squares harmonic split: {error}"))?;
    let exact = &b * f_star;
    Ok((0..delta.len()).map(|i| delta[i] - exact[i]).collect())
}
