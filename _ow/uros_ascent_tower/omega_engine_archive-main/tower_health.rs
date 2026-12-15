use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct TowerHealth {
    pub coboundary_residual: f64,
    pub tower_entropy: f64,
    pub max_dependency_depth: usize,
    pub holonomy_drift: f64,
    pub generator_compression_ratio: f64,
    pub convergence_rate: f64,
    pub overall_lambda_utilization: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct TowerAuditResult {
    pub health_score: f64,
    pub notes: Vec<String>,
}
