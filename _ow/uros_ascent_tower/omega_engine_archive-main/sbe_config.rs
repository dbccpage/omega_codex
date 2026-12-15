#[derive(Debug, Clone)]
pub struct SBEConfig {
    pub hilbert_dim: usize,
    pub coherence_threshold: f64,
    pub entropy_threshold: f64,
}

impl Default for SBEConfig {
    fn default() -> Self {
        Self {
            hilbert_dim: 28,
            coherence_threshold: 0.1,
            entropy_threshold: 5.0,
        }
    }
}
