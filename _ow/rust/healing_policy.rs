// Configuration
// ---------------------------------------------------------------------------

/// Configuration for the healing loop iteration bounds.
#[derive(Debug, Clone, Copy)]
pub struct HealingConfig {
    /// Maximum iterations before aborting.
    pub max_iterations: usize,
    /// H1 threshold below which we consider the tear closed.
    pub h1_threshold: f64,
    /// Decay factor for H1 per healing step (baseline).
    pub h1_decay_rate: f64,
    /// Minimum progress per step to avoid stagnation detection.
    pub min_progress: f64,
    /// Maximum outer healing rounds before capping.
    /// Each round is a complete heal attempt; if all rounds exhaust
    /// without success, the loop returns `CappedAtRound`.
    pub max_rounds: usize,
}

