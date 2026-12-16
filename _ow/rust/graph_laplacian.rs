// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__graph_laplacian.rs bytes=4619 sha256=ca68a045a484b263a1102801bc09383a3f0272b1ee01b0b46553966e1b88bc94
//! Graph Laplacian and spectral graph structure — canonical Tower address.
//!
//! ```text
//! l031: Graph Theory
//!   ├── GraphLaplacian        — L = D − A
//!   ├── from_adjacency        — weighted adjacency → Laplacian
//!   ├── from_edges            — edge list → Laplacian
//!   ├── from_correlations     — correlation map → Laplacian
//!   ├── spectral_gap          — λ₁ (connectivity / mixing time)
//!   └── connected_components  — via zero eigenvalues
//! ```
//!
//! The graph Laplacian is a **graph-theoretic** object.
//! It lives at l031 because it IS graph theory.
//! The heat kernel (l012) and quantum walk (l049) consume it.

pub use crate::ascent::lambdas::l097::sbe::spectral::{GraphLaplacian, SpectralEvolutionParams};

pub use crate::ascent::lambdas::l097::sbe::lanczos::spectral_gap_lanczos;

#[cfg(test)]
mod tests {
    use super::*;
    use nalgebra::DMatrix;

    #[test]
    fn test_laplacian_single_node() {
        // A single-node graph has a 1x1 zero Laplacian.
        let adj = DMatrix::zeros(1, 1);
        let lap = GraphLaplacian::from_adjacency(&adj);
        assert_eq!(lap.dim, 1);
        assert!((lap.matrix[(0, 0)]).abs() < 1e-10);
    }

    #[test]
    fn test_laplacian_complete_graph_k3() {
        // K3: adjacency is all-ones minus identity.
        // Laplacian of K_n has eigenvalue 0 (multiplicity 1) and n (multiplicity n-1).
        let n = 3;
        let mut adj = DMatrix::from_element(n, n, 1.0);
        for i in 0..n {
            adj[(i, i)] = 0.0;
        }
        let lap = GraphLaplacian::from_adjacency(&adj);

        // Degree of each vertex in K3 is 2, so diagonal = 2, off-diagonal = -1.
        for i in 0..n {
            assert!((lap.matrix[(i, i)] - 2.0).abs() < 1e-10);
            for j in 0..n {
                if i != j {
                    assert!((lap.matrix[(i, j)] - (-1.0)).abs() < 1e-10);
                }
            }
        }

        // Eigenvalues: 0 (x1) and 3 (x2).
        let (evals, _) = lap.eigen();
        assert!(evals[0].abs() < 1e-10, "smallest eigenvalue must be 0");
        assert!((evals[1] - 3.0).abs() < 1e-8, "eigenvalue should be n=3");
        assert!((evals[2] - 3.0).abs() < 1e-8, "eigenvalue should be n=3");
    }

    #[test]
    fn test_laplacian_symmetric_positive_semidefinite() {
        // Build a path graph P4: 0-1-2-3.
        let edges = vec![(0, 1), (1, 2), (2, 3)];
        let lap = GraphLaplacian::from_edges(4, &edges);

        // Check symmetry.
        for i in 0..4 {
            for j in 0..4 {
                assert!(
                    (lap.matrix[(i, j)] - lap.matrix[(j, i)]).abs() < 1e-10,
                    "Laplacian must be symmetric"
                );
            }
        }

        // Check positive semi-definiteness: all eigenvalues >= 0.
        let (evals, _) = lap.eigen();
        for &ev in &evals {
            assert!(ev >= -1e-10, "eigenvalues must be non-negative, got {}", ev);
        }
    }

    #[test]
    fn test_laplacian_smallest_eigenvalue_zero() {
        // For any connected graph, the smallest eigenvalue is 0.
        let edges = vec![(0, 1), (1, 2), (0, 2)]; // triangle
        let lap = GraphLaplacian::from_edges(3, &edges);
        let (evals, _) = lap.eigen();
        assert!(evals[0].abs() < 1e-10, "smallest eigenvalue must be 0");
    }

    #[test]
    fn test_spectral_gap_connected_vs_disconnected() {
        // Connected graph: spectral gap > 0.
        let connected = GraphLaplacian::from_edges(3, &[(0, 1), (1, 2), (0, 2)]);
        assert!(
            connected.spectral_gap() > 1e-5,
            "connected graph has positive spectral gap"
        );

        // Disconnected graph (two isolated nodes + one edge): spectral gap = 0
        // because there are at least 2 zero eigenvalues.
        let disconnected = GraphLaplacian::from_edges(4, &[(0, 1)]);
        let components = disconnected.connected_components();
        assert!(components >= 2, "should have multiple connected components");
    }

    #[test]
    fn test_from_edges_empty_graph() {
        // No edges: Laplacian is zero matrix.
        let lap = GraphLaplacian::from_edges(3, &[]);
        for i in 0..3 {
            for j in 0..3 {
                assert!((lap.matrix[(i, j)]).abs() < 1e-10);
            }
        }
        // All eigenvalues zero means 3 connected components (isolated nodes).
        assert_eq!(lap.connected_components(), 3);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__graph_laplacian.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__graph_laplacian.rs bytes=3050 sha256=a0a14b21a629685fb1384eb330eb87f561ee4dba913fe917b61c7c3d5ceacacf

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__graph_laplacian.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__linear__graph_laplacian.rs bytes=406 sha256=5fa7c56cc8575af9aa0778aedcc902be5716fca396737d6030ddb22347d4df9b
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;

pub fn graph_laplacian_dense(graph: &FinitePosetGraph) -> Vec<f64> {
    let n = graph.node_count();
    let mut lap = vec![0.0; n * n];

    for &(i, j) in graph.edges() {
        lap[i * n + i] += 1.0;
        lap[j * n + j] += 1.0;
        lap[i * n + j] -= 1.0;
        lap[j * n + i] -= 1.0;
    }

    lap
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__linear__graph_laplacian.rs
