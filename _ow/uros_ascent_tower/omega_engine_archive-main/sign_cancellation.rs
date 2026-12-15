use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SignCancellationPattern {
    HighFrequencyOscillation,
    LargeTermCancellation,
    TopologicalObstruction,
    KoszulAccumulation,
    None,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignCancellationSignature {
    pub pattern: SignCancellationPattern,
    pub severity: f64,
    pub affected_steps: Vec<u32>,
}
