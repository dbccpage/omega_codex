use crate::obstruction_engine::types::sheaf_cohomology_result::SheafCohomologyResult;
use crate::obstruction_engine::types::sheaf_edge::SheafEdge;

pub struct SheafCohomologyChecker;

impl SheafCohomologyChecker {
    const SVD_TOLERANCE: f64 = 1e-10;

    pub fn build_coboundary_matrix(
        n_configs: usize,
        edges: &[SheafEdge],
    ) -> nalgebra::DMatrix<f64> {
        let n_edges = edges.len();
        let mut d = nalgebra::DMatrix::zeros(n_edges, n_configs);

        for (row, edge) in edges.iter().enumerate() {
            if edge.config_g < n_configs {
                d[(row, edge.config_g)] = -1.0;
            }
            if edge.config_h < n_configs {
                d[(row, edge.config_h)] = 1.0;
            }
        }

        d
    }

    /// Compute the zeroth cohomology H⁰ = ker(D).
    pub fn compute_h0(
        n_configs: usize,
        edges: &[SheafEdge],
    ) -> Result<SheafCohomologyResult, String> {
        if n_configs == 0 || edges.is_empty() {
            return Ok(SheafCohomologyResult {
                c0_dim: n_configs,
                c1_dim: edges.len(),
                h0_dim: n_configs,
                is_separated: n_configs > 1,
                singular_values: vec![],
                converged: true,
                residual: 0.0,
                tolerance_used: Self::SVD_TOLERANCE,
            });
        }

        let d = Self::build_coboundary_matrix(n_configs, edges);
        let n_edges = edges.len();

        let threshold = Self::SVD_TOLERANCE;

        if let Some(svd) = nalgebra::SVD::try_new(d, true, true, threshold, 100) {
            let singular_values: Vec<f64> = svd.singular_values.iter().copied().collect();
            let rank = singular_values.iter().filter(|&&v| v > threshold).count();
            let h0_dim = n_configs.saturating_sub(rank);
            let residual = singular_values
                .iter()
                .copied()
                .filter(|value| *value <= threshold)
                .fold(0.0, f64::max);

            Ok(SheafCohomologyResult {
                c0_dim: n_configs,
                c1_dim: n_edges,
                h0_dim,
                is_separated: h0_dim > 1,
                singular_values,
                converged: true,
                residual,
                tolerance_used: threshold,
            })
        } else {
            Err("SVD did not converge within 100 iterations".to_string())
        }
    }

    /// Computes the Sheaf Laplacian (Δ_0 = D^T * D) and its spectral gap (λ_min).
    pub fn compute_laplacian_and_spectral_gap(
        n_configs: usize,
        edges: &[SheafEdge],
    ) -> (nalgebra::DMatrix<f64>, Option<f64>) {
        let d = Self::build_coboundary_matrix(n_configs, edges);
        let laplacian = d.transpose() * d;

        let sym_eigen = nalgebra::SymmetricEigen::new(laplacian.clone());
        let mut eigenvalues: Vec<f64> = sym_eigen.eigenvalues.iter().copied().collect();
        eigenvalues.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));

        let threshold = Self::SVD_TOLERANCE;
        let spectral_gap = eigenvalues.iter().find(|&&v| v > threshold).copied();

        (laplacian, spectral_gap)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_build_coboundary_identity_like() {
        let edges = vec![SheafEdge {
            config_g: 0,
            config_h: 1,
            process_id: 0,
        }];
        let d = SheafCohomologyChecker::build_coboundary_matrix(2, &edges);
        assert_eq!(d.nrows(), 1);
        assert_eq!(d.ncols(), 2);
        assert!((d[(0, 0)] - (-1.0)).abs() < 1e-10);
        assert!((d[(0, 1)] - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_build_coboundary_empty_edges() {
        let d = SheafCohomologyChecker::build_coboundary_matrix(3, &[]);
        assert_eq!(d.nrows(), 0);
        assert_eq!(d.ncols(), 3);
    }

    #[test]
    fn test_svd_identity_coboundary() {
        let edges = vec![SheafEdge {
            config_g: 0,
            config_h: 1,
            process_id: 0,
        }];
        let result = SheafCohomologyChecker::compute_h0(2, &edges).unwrap();
        assert_eq!(result.c0_dim, 2);
        assert_eq!(result.c1_dim, 1);
        assert!(!result.singular_values.is_empty());
        let sv = result.singular_values[0];
        assert!(
            (sv - 2.0_f64.sqrt()).abs() < 1e-8,
            "singular value should be sqrt(2), got {}",
            sv
        );
        assert_eq!(result.h0_dim, 1);
        assert!(!result.is_separated);
    }

    #[test]
    fn test_svd_rank1_obstruction() {
        let edges = vec![
            SheafEdge {
                config_g: 0,
                config_h: 1,
                process_id: 0,
            },
            SheafEdge {
                config_g: 1,
                config_h: 2,
                process_id: 1,
            },
            SheafEdge {
                config_g: 0,
                config_h: 2,
                process_id: 2,
            },
        ];
        let result = SheafCohomologyChecker::compute_h0(3, &edges).unwrap();
        assert_eq!(result.c0_dim, 3);
        assert_eq!(result.c1_dim, 3);
        assert_eq!(result.h0_dim, 1);
        assert!(!result.is_separated);
        for &sv in &result.singular_values {
            assert!(sv >= -1e-10, "singular values must be non-negative");
        }
    }

    #[test]
    fn test_no_edges_gives_full_h0() {
        let result = SheafCohomologyChecker::compute_h0(5, &[]).unwrap();
        assert_eq!(result.h0_dim, 5);
        assert!(result.is_separated); // 5 disconnected nodes = separated!
    }

    #[test]
    fn test_laplacian_positive_semidefinite() {
        let edges = vec![
            SheafEdge {
                config_g: 0,
                config_h: 1,
                process_id: 0,
            },
            SheafEdge {
                config_g: 1,
                config_h: 2,
                process_id: 1,
            },
        ];
        let (laplacian, spectral_gap) =
            SheafCohomologyChecker::compute_laplacian_and_spectral_gap(3, &edges);

        let n = laplacian.nrows();
        for i in 0..n {
            for j in 0..n {
                assert!(
                    (laplacian[(i, j)] - laplacian[(j, i)]).abs() < 1e-10,
                    "Sheaf Laplacian must be symmetric"
                );
            }
        }

        assert!(
            spectral_gap.is_some(),
            "connected graph should have spectral gap"
        );
        assert!(
            spectral_gap.unwrap() > 0.0,
            "spectral gap should be positive"
        );
    }

    #[test]
    fn test_laplacian_no_edges_zero() {
        let (laplacian, spectral_gap) =
            SheafCohomologyChecker::compute_laplacian_and_spectral_gap(3, &[]);
        for i in 0..3 {
            for j in 0..3 {
                assert!(
                    (laplacian[(i, j)]).abs() < 1e-10,
                    "no-edge Laplacian should be zero"
                );
            }
        }
        assert!(spectral_gap.is_none(), "no-edge graph has no spectral gap");
    }
}
