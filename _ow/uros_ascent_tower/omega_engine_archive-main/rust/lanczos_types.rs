#[derive(Debug, Clone)]
pub struct LanczosConfig {
    pub zero_tolerance: f64,
    pub invariant_subspace_tolerance: f64,
    pub asymmetry_tolerance: f64,
}

impl Default for LanczosConfig {
    fn default() -> Self {
        Self {
            zero_tolerance: 1e-15,
            invariant_subspace_tolerance: 1e-12,
            asymmetry_tolerance: 1e-10,
        }
    }
}

#[derive(Debug, Clone)]
pub struct LanczosResult {
    pub eigenvalues: Vec<f64>,
    pub eigenvectors: Option<nalgebra::DMatrix<f64>>,
    pub iterations: usize,
    pub residuals: Vec<f64>,
    pub max_residual: f64,
    pub tolerance_used: f64,
    pub converged: bool,
}
