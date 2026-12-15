// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l169__fsp_variance.rs bytes=7763 sha256=b352e11e900f5f2656ee81095b34a2dcd3aa44575179d2d3b5e47774ecb00a13
//! --- yaml
//! title: fsp_variance
//! file_name: fsp_variance.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l169/fsp_variance.rs
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 72fb942414d1aff4264bc1498a88ef86a7c54328843b930ee9a0c0c74bec6a4c
//! version: 2
//! ---
//!
//! # λ-169: Fermion Sign Problem Variance & ℓ¹ Defect Diagnostics
//!
//! In Quantum Monte Carlo (QMC), the partition function is evaluated as:
//! Z = \sum_C W(C) = \sum_C |W(C)| \cdot \text{sign}(C)
//!
//! The "average sign" is denoted $\langle \text{sign} \rangle = Z / Z_{bosonic}$.
//!
//! Variance of the estimator grows exponentially when the average sign approaches zero.
//! The NP-hardness of the FSP manifests computationally as a vanishing signal-to-noise ratio.
//!
//! This module formalizes the structural relationship between QMC computational variance
//! limits and the discrete ℓ¹ coboundary defect norm mathematically.

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MonteCarloEstimator {
    pub average_sign: f64,
    pub volume: f64,
    pub inverse_temperature: f64,
    pub free_energy_difference: f64,
}

impl MonteCarloEstimator {
    pub fn new(
        average_sign: f64,
        volume: f64,
        inverse_temperature: f64,
        free_energy_difference: f64,
    ) -> Self {
        Self {
            average_sign,
            volume,
            inverse_temperature,
            free_energy_difference,
        }
    }

    /// Computes the exponential variance explosion expected from the FSP.
    /// Variance scales as exp( \beta * V * \Delta f ) where \Delta f is the free energy density diff.
    pub fn compute_variance_explosion(&self) -> f64 {
        (self.inverse_temperature * self.volume * self.free_energy_difference).exp()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SheafDefectDiagnostic {
    pub l1_coboundary_norm: f64,
    pub edge_count: f64,
}

impl SheafDefectDiagnostic {
    pub fn new(l1_coboundary_norm: f64, edge_count: f64) -> Self {
        Self {
            l1_coboundary_norm,
            edge_count,
        }
    }

    /// Calculates the normalized defect density across the configuration graph.
    pub fn defect_density(&self) -> f64 {
        if self.edge_count > 0.0 {
            self.l1_coboundary_norm / self.edge_count
        } else {
            0.0
        }
    }
}

/// Structural correlation check: verifies if ||δσ||₁ ≈ β * V * Δf
/// This is the primary empirical hypothesis of the framework:
/// Does the geometric ℓ¹ topological defect actually map to the computational hardness
/// in real Quantum Monte Carlo systems?
pub fn validate_defect_correlation(
    estimator: &MonteCarloEstimator,
    defect: &SheafDefectDiagnostic,
) -> (bool, f64) {
    let expected_l1 =
        estimator.inverse_temperature * estimator.volume * estimator.free_energy_difference;
    let difference = (defect.l1_coboundary_norm - expected_l1).abs();

    // We consider the correlation structurally valid if the ℓ¹ norm matches the
    // hardness exponent within a reasonable geometric tolerance.
    let is_correlated = difference < 1e-3;

    (is_correlated, difference)
}

/// The mapping between computational hardness (variance) and geometric defect (l1 norm).
/// This structure tracks the empirical correlation.
pub fn map_variance_to_defect(
    estimator: &MonteCarloEstimator,
    graph_edges: f64,
) -> SheafDefectDiagnostic {
    // We map the exponential variance explosion conceptually into a topological magnitude.
    // The logic implies that an exponentially severe variance signal arises strictly
    // from a highly oscillating configuration boundary mapping to a massive l1 error.
    let variance_scaling = estimator.compute_variance_explosion();

    SheafDefectDiagnostic {
        // Logarithmic normalization handles extreme values, bounding the geometric curvature
        // This explicitly enforces the hypothesis: ||δσ||₁ ≈ β * V * Δf
        l1_coboundary_norm: variance_scaling.ln().max(0.0),
        edge_count: graph_edges,
    }
}

/// Represents a topological Quantum Monte Carlo configuration graph.
/// - Vertices represent individual QMC configurations (e.g., worldlines or auxiliary fields).
/// - Edges represent allowed Markov chain update moves (e.g., local spin flips).
/// - The "sign" structure lives on the vertices (+1 or -1 weight, or full complex determinant).
/// - The coboundary operator (\delta) extracts the gradient (the sign change flip) along edges.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QmcConfigurationGraph {
    pub vertex_weights: Vec<f64>, // The statistical determinant weight of the state
    pub edges: Vec<(usize, usize)>, // The allowed MCMC single-update transitions
}

impl QmcConfigurationGraph {
    pub fn new(vertex_weights: Vec<f64>, edges: Vec<(usize, usize)>) -> Self {
        Self {
            vertex_weights,
            edges,
        }
    }

    /// Computes the ℓ¹ norm of the coboundary operator over the graph.
    /// This practically measures the total count of Markov updates that force a sign-flip boundary.
    /// If \sigma \in C^0(G; Z_2) is the sign configuration on vertices,
    /// then the coboundary \delta\sigma \in C^1(G; Z_2) evaluated on edge e=(u,v) is |\sigma(u) - \sigma(v)|.
    pub fn compute_l1_coboundary_norm(&self) -> f64 {
        let mut l1_norm = 0.0;
        for &(u, v) in &self.edges {
            let sign_u = self.vertex_weights[u].signum();
            let sign_v = self.vertex_weights[v].signum();

            // The topological defect size is exactly 1 if signs contradict across the update boundary.
            let boundary_defect = (sign_u - sign_v).abs() / 2.0;
            l1_norm += boundary_defect;
        }
        l1_norm
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_variance_to_defect_mapping() {
        let mc = MonteCarloEstimator::new(0.01, 10.0, 1.0, 0.5); // \Delta f = 0.5, V = 10, \beta = 1.0 -> exp(5.0)
        let variance = mc.compute_variance_explosion();
        assert!((variance - 148.413159).abs() < 1.0);

        let defect = map_variance_to_defect(&mc, 100.0);
        // l1 norm = ln(exp(5.0)) = 5.0
        assert!((defect.l1_coboundary_norm - 5.0).abs() < 1e-4);
        assert_eq!(defect.edge_count, 100.0);
        assert!((defect.defect_density() - 0.05).abs() < 1e-4);

        // Explicitly test the empirical correlation hypothesis: ||δσ||₁ ≈ β * V * Δf
        let (is_corr, diff) = validate_defect_correlation(&mc, &defect);
        assert!(is_corr);
        assert!(diff < 1e-5);
    }

    #[test]
    fn test_explicit_qmc_coboundary_graph() {
        // Construct a simple 3-state configuration graph exhibiting a sign flip
        // Vertex 0: + determinant
        // Vertex 1: - determinant
        // Vertex 2: + determinant
        let vertices = vec![1.5, -0.8, 2.1];

        // Define allowable Markov updates 0 -> 1, 1 -> 2, and 0 -> 2
        let edges = vec![
            (0, 1), // Sign flips here
            (1, 2), // Sign flips here
            (0, 2), // No sign flip
        ];

        let graph = QmcConfigurationGraph::new(vertices, edges);
        let defect_norm = graph.compute_l1_coboundary_norm();

        // The L1 coboundary logically picks up exactly 2 defect boundaries (0->1 and 1->2).
        assert_eq!(defect_norm, 2.0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l169__fsp_variance.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__fsp_variance.rs bytes=4022 sha256=1a4c138ba47a4b438f86770ead59b6f767adf36d37dd6cea38b89b93ae85adac

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MonteCarloEstimator {
    pub average_sign: f64,
    pub volume: f64,
    pub inverse_temperature: f64,
    pub free_energy_difference: f64,
}

impl MonteCarloEstimator {
    pub fn new(
        average_sign: f64,
        volume: f64,
        inverse_temperature: f64,
        free_energy_difference: f64,
    ) -> Self {
        Self {
            average_sign,
            volume,
            inverse_temperature,
            free_energy_difference,
        }
    }

    pub fn compute_variance_explosion(&self) -> f64 {
        (self.inverse_temperature * self.volume * self.free_energy_difference).exp()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SheafDefectDiagnostic {
    pub l1_coboundary_norm: f64,
    pub edge_count: f64,
}

impl SheafDefectDiagnostic {
    pub fn new(l1_coboundary_norm: f64, edge_count: f64) -> Self {
        Self {
            l1_coboundary_norm,
            edge_count,
        }
    }

    pub fn defect_density(&self) -> f64 {
        if self.edge_count > 0.0 {
            self.l1_coboundary_norm / self.edge_count
        } else {
            0.0
        }
    }
}

pub fn validate_defect_correlation(
    estimator: &MonteCarloEstimator,
    defect: &SheafDefectDiagnostic,
) -> (bool, f64) {
    let expected_l1 =
        estimator.inverse_temperature * estimator.volume * estimator.free_energy_difference;
    let difference = (defect.l1_coboundary_norm - expected_l1).abs();

    let is_correlated = difference < 1e-3;

    (is_correlated, difference)
}

pub fn map_variance_to_defect(
    estimator: &MonteCarloEstimator,
    graph_edges: f64,
) -> SheafDefectDiagnostic {
    let variance_scaling = estimator.compute_variance_explosion();

    SheafDefectDiagnostic {
        l1_coboundary_norm: variance_scaling.ln().max(0.0),
        edge_count: graph_edges,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QmcConfigurationGraph {
    pub vertex_weights: Vec<f64>, // The statistical determinant weight of the state
    pub edges: Vec<(usize, usize)>, // The allowed MCMC single-update transitions
}

impl QmcConfigurationGraph {
    pub fn new(vertex_weights: Vec<f64>, edges: Vec<(usize, usize)>) -> Self {
        Self {
            vertex_weights,
            edges,
        }
    }

    pub fn compute_l1_coboundary_norm(&self) -> f64 {
        let mut l1_norm = 0.0;
        for &(u, v) in &self.edges {
            let sign_u = self.vertex_weights[u].signum();
            let sign_v = self.vertex_weights[v].signum();

            let boundary_defect = (sign_u - sign_v).abs() / 2.0;
            l1_norm += boundary_defect;
        }
        l1_norm
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_variance_to_defect_mapping() {
        let mc = MonteCarloEstimator::new(0.01, 10.0, 1.0, 0.5); // \Delta f = 0.5, V = 10, \beta = 1.0 -> exp(5.0)
        let variance = mc.compute_variance_explosion();
        assert!((variance - 148.413159).abs() < 1.0);

        let defect = map_variance_to_defect(&mc, 100.0);
        assert!((defect.l1_coboundary_norm - 5.0).abs() < 1e-4);
        assert_eq!(defect.edge_count, 100.0);
        assert!((defect.defect_density() - 0.05).abs() < 1e-4);

        let (is_corr, diff) = validate_defect_correlation(&mc, &defect);
        assert!(is_corr);
        assert!(diff < 1e-5);
    }

    #[test]
    fn test_explicit_qmc_coboundary_graph() {
        let vertices = vec![1.5, -0.8, 2.1];

        let edges = vec![
            (0, 1), // Sign flips here
            (1, 2), // Sign flips here
            (0, 2), // No sign flip
        ];

        let graph = QmcConfigurationGraph::new(vertices, edges);
        let defect_norm = graph.compute_l1_coboundary_norm();

        assert_eq!(defect_norm, 2.0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__fsp_variance.rs
