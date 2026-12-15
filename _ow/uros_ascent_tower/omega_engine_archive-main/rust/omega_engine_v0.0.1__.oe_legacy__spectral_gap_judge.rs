
use crate::ascent::lambdas::l301::purity_judge::GovernanceVerdict;
use nalgebra::{DMatrix, SymmetricEigen};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct GraphInput {
    pub n: usize,
    pub edges: Vec<(usize, usize)>,
    pub labels: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SpectralGapVerdict {
    pub fiedler_value: f64,
    pub lambda_max: f64,
    pub normalized_gap: f64,
    pub fiedler_vector: Vec<f64>,
    pub verdict: GovernanceVerdict,
}

pub fn judge_spectral_gap(graph: &GraphInput) -> SpectralGapVerdict {
    let n = graph.n;

    if n <= 1 {
        return SpectralGapVerdict {
            fiedler_value: 0.0,
            lambda_max: 0.0,
            normalized_gap: 0.0,
            fiedler_vector: vec![0.0; n],
            verdict: GovernanceVerdict::Pass,
        };
    }

    let mut adj = DMatrix::<f64>::zeros(n, n);
    for &(i, j) in &graph.edges {
        if i < n && j < n {
            adj[(i, j)] = 1.0;
            adj[(j, i)] = 1.0;
        }
    }

    let mut laplacian = DMatrix::<f64>::zeros(n, n);
    for i in 0..n {
        let degree: f64 = adj.row(i).sum();
        laplacian[(i, i)] = degree;
    }

    laplacian -= &adj;

    let eigen = SymmetricEigen::new(laplacian);
    let mut eigenvalues: Vec<f64> = eigen.eigenvalues.iter().copied().collect();
    eigenvalues.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));

    let fiedler_value = if eigenvalues.len() >= 2 {
        eigenvalues[1].max(0.0)
    } else {
        0.0
    };

    let lambda_max = eigenvalues.last().copied().unwrap_or(0.0).max(1e-15);
    let normalized_gap = fiedler_value / lambda_max;

    let fiedler_idx = {
        let mut sorted_indices: Vec<usize> = (0..eigen.eigenvalues.len()).collect();
        sorted_indices.sort_by(|&a, &b| {
            eigen.eigenvalues[a]
                .partial_cmp(&eigen.eigenvalues[b])
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        if sorted_indices.len() >= 2 {
            sorted_indices[1]
        } else {
            0
        }
    };

    let fiedler_vector: Vec<f64> = (0..n)
        .map(|i| eigen.eigenvectors[(i, fiedler_idx)])
        .collect();

    let verdict = if normalized_gap > 0.10 {
        GovernanceVerdict::Pass
    } else if normalized_gap > 0.02 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    SpectralGapVerdict {
        fiedler_value,
        lambda_max,
        normalized_gap,
        fiedler_vector,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_complete_graph_has_large_gap() {
        let graph = GraphInput {
            n: 4,
            edges: vec![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
            labels: vec!["L1".into(), "L2".into(), "L3".into(), "L4".into()],
        };
        let v = judge_spectral_gap(&graph);
        assert!(
            v.normalized_gap > 0.5,
            "K₄ should have gap ~ 1.0, got {}",
            v.normalized_gap
        );
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_path_graph_has_small_gap() {
        let graph = GraphInput {
            n: 10,
            edges: (0..9).map(|i| (i, i + 1)).collect(),
            labels: (0..10).map(|i| format!("L{}", i)).collect(),
        };
        let v = judge_spectral_gap(&graph);
        assert!(v.fiedler_value > 0.0, "Path graph should be connected");
        assert!(
            v.normalized_gap < 0.15,
            "Path graph should have small spectral gap"
        );
    }

    #[test]
    fn test_disconnected_graph_halts() {
        let graph = GraphInput {
            n: 2,
            edges: vec![],
            labels: vec!["L1".into(), "L2".into()],
        };
        let v = judge_spectral_gap(&graph);
        assert!(
            v.fiedler_value < 1e-10,
            "Disconnected graph should have λ₂ = 0"
        );
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
