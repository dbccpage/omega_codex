
pub use crate::ascent::algebra::lambdas::l015::entropy::{entropy_rate, is_converging, shannon};

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
pub enum QuipPhase {
    Unobserved,
    Exploring,
    Crystallizing,
    Disrupted,
    SignOscillating,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EntropyTracker {
    pub plateau_window: usize,
    pub plateau_threshold: f64,
    pub spike_threshold: f64,
    pub oscillation_threshold: usize,
}

impl Default for EntropyTracker {
    fn default() -> Self {
        Self {
            plateau_window: 5,
            plateau_threshold: 0.05,
            spike_threshold: 0.5,
            oscillation_threshold: 4,
        }
    }
}

impl EntropyTracker {
    pub fn detect_phase(&self, history: &[f64]) -> QuipPhase {
        if history.len() < 2 {
            return QuipPhase::Unobserved;
        }

        let n = history.len();

        let last_delta = (history[n - 1] - history[n - 2]).abs();
        if last_delta > self.spike_threshold {
            return QuipPhase::Disrupted;
        }

        let deltas: Vec<f64> = history.windows(2).map(|w| w[1] - w[0]).collect();
        if deltas.len() >= self.oscillation_threshold {
            let recent = &deltas[deltas.len() - self.oscillation_threshold..];
            let sign_changes = recent
                .windows(2)
                .filter(|w| (w[0] > 0.0) != (w[1] > 0.0))
                .count();
            if sign_changes >= self.oscillation_threshold - 1 {
                return QuipPhase::SignOscillating;
            }
        }

        if history.len() >= self.plateau_window {
            let window = &history[history.len() - self.plateau_window..];
            let mean = window.iter().sum::<f64>() / window.len() as f64;
            let variance =
                window.iter().map(|x| (x - mean).powi(2)).sum::<f64>() / window.len() as f64;

            if variance < self.plateau_threshold {
                if history.last() < history.first() {
                    return QuipPhase::Crystallizing;
                }
                return QuipPhase::Exploring;
            }
        }

        if deltas.len() >= 3 {
            let recent_deltas = &deltas[deltas.len().saturating_sub(3)..];
            if recent_deltas.iter().all(|&d| d < 0.0) {
                return QuipPhase::Crystallizing;
            }
        }

        QuipPhase::Exploring
    }
}
