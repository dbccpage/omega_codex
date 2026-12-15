//! solver_descent_evaluator.rs
//!
//! Evaluates topological descent and accepts/rejects search candidates.

pub struct DescentEvaluator {
    pub score_threshold: f64,
}

impl DescentEvaluator {
    pub fn new(score_threshold: f64) -> Self {
        Self { score_threshold }
    }

    pub fn is_accepted(&self, score: f64) -> bool {
        score >= self.score_threshold
    }
}
