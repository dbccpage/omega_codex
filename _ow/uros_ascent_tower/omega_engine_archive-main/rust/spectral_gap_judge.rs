// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l303__spectral_gap_judge.rs bytes=6914 sha256=d16a75257bca127f1a1844c04ed82a84338c28e827a05c84ecab931ac58f6b42
//! L303 — Spectral Gap Judge
//!
//! **Operator:** Algebraic connectivity (Fiedler value) of the tower dependency graph.
//!
//! The normalized spectral gap λ₂/λ_max of the graph Laplacian determines
//! how well-connected the tower subgraph is. A small gap means the graph
//! is fragile — close to disconnecting into components that can't compose.
//!
//! ```text
//! L = D - A   (unnormalized graph Laplacian)
//! gap = λ₂(L) / λ_max(L)
//!
//! gap > 0.10 → Pass   (robust connectivity)
//! gap > 0.02 → Warn   (fragile topology)
//! gap ≤ 0.02 → Halt   (near-disconnection — tower decoheres)
//! ```
//!
//! The Fiedler vector (eigenvector of λ₂) identifies the "weakest cut" —
//! which lambdas are most at risk of becoming isolated.

use crate::ascent::lambdas::l301::purity_judge::GovernanceVerdict;
use nalgebra::{DMatrix, SymmetricEigen};
use serde::{Deserialize, Serialize};

// ============================================================================
// Types
// ============================================================================

/// Adjacency structure for spectral analysis.
#[derive(Debug, Clone)]
pub struct GraphInput {
    /// Number of nodes (lambdas).
    pub n: usize,
    /// Undirected edges as (i, j) pairs (0-indexed).
    pub edges: Vec<(usize, usize)>,
    /// Optional node labels for reporting.
    pub labels: Vec<String>,
}

/// Result of a spectral gap judgment.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SpectralGapVerdict {
    /// The Fiedler value λ₂ (algebraic connectivity).
    pub fiedler_value: f64,
    /// Maximum eigenvalue of the Laplacian.
    pub lambda_max: f64,
    /// Normalized spectral gap: λ₂ / λ_max.
    pub normalized_gap: f64,
    /// The Fiedler vector — identifies the weakest partition.
    pub fiedler_vector: Vec<f64>,
    /// The verdict.
    pub verdict: GovernanceVerdict,
}

// ============================================================================
// Operator
// ============================================================================

/// Build the graph Laplacian L = D - A and compute its spectral gap.
///
/// This is the core JUDGE operator:
/// ```text
/// spectral_gap: GraphInput → SpectralGapVerdict
/// ```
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

    // Build adjacency matrix
    let mut adj = DMatrix::<f64>::zeros(n, n);
    for &(i, j) in &graph.edges {
        if i < n && j < n {
            adj[(i, j)] = 1.0;
            adj[(j, i)] = 1.0;
        }
    }

    // Degree matrix
    let mut laplacian = DMatrix::<f64>::zeros(n, n);
    for i in 0..n {
        let degree: f64 = adj.row(i).sum();
        laplacian[(i, i)] = degree;
    }

    // L = D - A
    laplacian -= &adj;

    // Eigendecomposition
    let eigen = SymmetricEigen::new(laplacian);
    let mut eigenvalues: Vec<f64> = eigen.eigenvalues.iter().copied().collect();
    eigenvalues.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));

    // λ₁ ≈ 0 (algebraic multiplicity = # connected components)
    // λ₂ = Fiedler value (algebraic connectivity)
    let fiedler_value = if eigenvalues.len() >= 2 {
        eigenvalues[1].max(0.0)
    } else {
        0.0
    };

    let lambda_max = eigenvalues.last().copied().unwrap_or(0.0).max(1e-15);
    let normalized_gap = fiedler_value / lambda_max;

    // Extract Fiedler vector (eigenvector corresponding to λ₂)
    // nalgebra's SymmetricEigen stores eigenvectors as columns,
    // ordered by eigenvalue. Find the index of λ₂.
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

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_complete_graph_has_large_gap() {
        // K₄: complete graph on 4 nodes. All eigenvalues of L are {0, 4, 4, 4}.
        // gap = 4/4 = 1.0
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
        // P₁₀: path on 10 nodes. Fiedler value ~ 2(1 - cos(π/10)) ≈ 0.098
        // λ_max ~ 2(1 - cos(9π/10)) ≈ 3.902
        // gap ≈ 0.025 — borderline fragile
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
        // Two isolated nodes → λ₂ = 0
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l303__spectral_gap_judge.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__spectral_gap_judge.rs bytes=4195 sha256=5aaa412cedd92a18fedf1afb8894f694947c03b636a3cbe9ba7da3e182fdf308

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__spectral_gap_judge.rs
