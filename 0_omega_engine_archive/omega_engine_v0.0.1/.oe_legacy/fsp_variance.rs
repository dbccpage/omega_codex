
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
