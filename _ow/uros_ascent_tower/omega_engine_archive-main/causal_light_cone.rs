/// Causal light cone diagnostic variables.
///
/// These structures represent the causal transitions and constraints within the evaluation pipeline.
/// They have been isolated into the observables module as they are diagnostics and MUST NOT be used
/// to determine algebraic acceptance (which is the strict domain of the Descent Evaluator).

#[derive(Debug, Clone)]
pub struct CausalTransition {
    pub support_distance: usize,
    pub steps_elapsed: u32,
}

#[derive(Debug, Clone)]
pub struct CausalLightCone {
    pub v_lr: f64,
}

impl CausalLightCone {
    pub fn new(v_lr: f64) -> Self {
        assert!(v_lr.is_finite() && v_lr >= 0.0);
        Self { v_lr }
    }

    pub fn is_within_bound(&self, tx: &CausalTransition) -> bool {
        let steps = tx.steps_elapsed.max(1) as f64;
        (tx.support_distance as f64) <= self.v_lr * steps
    }

    pub fn max_support_distance(&self, steps_elapsed: u32) -> usize {
        (self.v_lr * steps_elapsed.max(1) as f64).floor() as usize
    }
}
