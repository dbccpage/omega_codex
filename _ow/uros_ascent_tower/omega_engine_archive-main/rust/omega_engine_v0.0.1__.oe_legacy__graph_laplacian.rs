
pub use crate::ascent::lambdas::l097::sbe::spectral::{GraphLaplacian, SpectralEvolutionParams};

pub use crate::ascent::lambdas::l097::sbe::lanczos::spectral_gap_lanczos;

#[cfg(test)]
mod tests {
    use super::*;
    use nalgebra::DMatrix;

    #[test]
    fn test_laplacian_single_node() {
        let adj = DMatrix::zeros(1, 1);
        let lap = GraphLaplacian::from_adjacency(&adj);
        assert_eq!(lap.dim, 1);
        assert!((lap.matrix[(0, 0)]).abs() < 1e-10);
    }

    #[test]
    fn test_laplacian_complete_graph_k3() {
        let n = 3;
        let mut adj = DMatrix::from_element(n, n, 1.0);
        for i in 0..n {
            adj[(i, i)] = 0.0;
        }
        let lap = GraphLaplacian::from_adjacency(&adj);

        for i in 0..n {
            assert!((lap.matrix[(i, i)] - 2.0).abs() < 1e-10);
            for j in 0..n {
                if i != j {
                    assert!((lap.matrix[(i, j)] - (-1.0)).abs() < 1e-10);
                }
            }
        }

        let (evals, _) = lap.eigen();
        assert!(evals[0].abs() < 1e-10, "smallest eigenvalue must be 0");
        assert!((evals[1] - 3.0).abs() < 1e-8, "eigenvalue should be n=3");
        assert!((evals[2] - 3.0).abs() < 1e-8, "eigenvalue should be n=3");
    }

    #[test]
    fn test_laplacian_symmetric_positive_semidefinite() {
        let edges = vec![(0, 1), (1, 2), (2, 3)];
        let lap = GraphLaplacian::from_edges(4, &edges);

        for i in 0..4 {
            for j in 0..4 {
                assert!(
                    (lap.matrix[(i, j)] - lap.matrix[(j, i)]).abs() < 1e-10,
                    "Laplacian must be symmetric"
                );
            }
        }

        let (evals, _) = lap.eigen();
        for &ev in &evals {
            assert!(ev >= -1e-10, "eigenvalues must be non-negative, got {}", ev);
        }
    }

    #[test]
    fn test_laplacian_smallest_eigenvalue_zero() {
        let edges = vec![(0, 1), (1, 2), (0, 2)]; // triangle
        let lap = GraphLaplacian::from_edges(3, &edges);
        let (evals, _) = lap.eigen();
        assert!(evals[0].abs() < 1e-10, "smallest eigenvalue must be 0");
    }

    #[test]
    fn test_spectral_gap_connected_vs_disconnected() {
        let connected = GraphLaplacian::from_edges(3, &[(0, 1), (1, 2), (0, 2)]);
        assert!(
            connected.spectral_gap() > 1e-5,
            "connected graph has positive spectral gap"
        );

        let disconnected = GraphLaplacian::from_edges(4, &[(0, 1)]);
        let components = disconnected.connected_components();
        assert!(components >= 2, "should have multiple connected components");
    }

    #[test]
    fn test_from_edges_empty_graph() {
        let lap = GraphLaplacian::from_edges(3, &[]);
        for i in 0..3 {
            for j in 0..3 {
                assert!((lap.matrix[(i, j)]).abs() < 1e-10);
            }
        }
        assert_eq!(lap.connected_components(), 3);
    }
}
