#[derive(Debug, Clone, Copy)]
pub struct L1MedianConfig {
    pub max_iter: usize,
    pub tol: f64,
    pub stagnation_window: usize,
}

impl Default for L1MedianConfig {
    fn default() -> Self {
        Self {
            max_iter: 200,
            tol: 1e-12,
            stagnation_window: 10,
        }
    }
}
