use nalgebra::DMatrix;

use crate::obstruction_engine::functionals::cycle_space_projector::compute_cycle_space_projector_graph_only;
use crate::obstruction_engine::functionals::density_from_h1::rank_one_density_from_residual;
use crate::obstruction_engine::types::density_matrix::DensityMatrix;

/// Final role: functional Ξ (canonical representative distortion).
/// Measures the trace distance between the density of the specific raw representative (ω)
/// and the density of the canonical harmonic representative (h₁ᶜ).
pub fn xi_representative_distortion_graph_only(
    n_nodes: usize,
    edges: &[(usize, usize)],
    omega: &[f64],
) -> Result<f64, String> {
    let projector = compute_cycle_space_projector_graph_only(n_nodes, edges)?;

    let omega_vec = nalgebra::DVector::from_column_slice(omega);
    let h1_can_vec = &projector * &omega_vec;
    let h1_canonical = h1_can_vec.as_slice();

    let rho_raw_opt = rank_one_density_from_residual(omega);
    let rho_can_opt = rank_one_density_from_residual(h1_canonical);

    // If both residuals vanish identically (or cleanly hit absolute 0), perfectly aligned
    if rho_raw_opt.is_none() && rho_can_opt.is_none() {
        return Ok(0.0);
    }

    // If one vanishes and the other is defined, then they are wildly displaced
    // Returning 1.0 corresponds to the trace norm of a valid density matrix minus a zero matrix.
    if rho_raw_opt.is_none() || rho_can_opt.is_none() {
        return Ok(1.0);
    }

    let rho_raw = rho_raw_opt.unwrap();
    let rho_can = rho_can_opt.unwrap();

    xi_from_densities(&rho_raw, &rho_can)
}

/// Ξ := ||ρ(ω) - ρ(h₁ᶜ)||₁
///
/// This is a strict trace-norm implementation mapping pure states algebraically.
pub fn xi_from_densities(rho_raw: &DensityMatrix, rho_can: &DensityMatrix) -> Result<f64, String> {
    if rho_raw.dim() != rho_can.dim() {
        return Err(format!(
            "dimension mismatch: raw dim {}, canonical dim {}",
            rho_raw.dim(),
            rho_can.dim()
        ));
    }

    let raw_mat = rho_raw.to_real_matrix()?;
    let can_mat = rho_can.to_real_matrix()?;
    let diff = raw_mat - can_mat;

    Ok(trace_norm_symmetric(&diff))
}

fn trace_norm_symmetric(m: &DMatrix<f64>) -> f64 {
    let sym = 0.5 * (m + m.transpose());
    let eig = nalgebra::SymmetricEigen::new(sym);

    eig.eigenvalues.iter().map(|v| v.abs()).sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn xi_zero_for_zero_omega() {
        let n_nodes = 3;
        let edges = vec![(0, 1), (1, 2), (2, 0)];
        let omega = vec![0.0, 0.0, 0.0];
        let xi = xi_representative_distortion_graph_only(n_nodes, &edges, &omega).unwrap();
        assert_eq!(xi, 0.0);
    }

    #[test]
    fn xi_zero_for_purely_harmonic_omega_on_triangle() {
        let n_nodes = 3;
        let edges = vec![(0, 1), (1, 2), (2, 0)];
        let omega = vec![1.0, 1.0, 1.0];
        let xi = xi_representative_distortion_graph_only(n_nodes, &edges, &omega).unwrap();
        assert!(xi < 1e-10);
    }

    #[test]
    fn xi_positive_for_distortion_residual() {
        let n_nodes = 3;
        let edges = vec![(0, 1), (1, 2), (2, 0)];
        // Omega has high gauge distortion
        let omega = vec![3.0, 1.0, 2.0];
        let xi = xi_representative_distortion_graph_only(n_nodes, &edges, &omega).unwrap();
        assert!(xi > 0.0);
    }

    #[test]
    fn xi_invariant_under_scaling() {
        let n_nodes = 3;
        let edges = vec![(0, 1), (1, 2), (2, 0)];
        let omega_a = vec![2.0, 3.0, 1.0];
        let omega_b = vec![4.0, 6.0, 2.0];

        let xi_a = xi_representative_distortion_graph_only(n_nodes, &edges, &omega_a).unwrap();
        let xi_b = xi_representative_distortion_graph_only(n_nodes, &edges, &omega_b).unwrap();

        assert!((xi_a - xi_b).abs() < 1e-10);
        assert!(xi_a > 0.0);
    }
}
