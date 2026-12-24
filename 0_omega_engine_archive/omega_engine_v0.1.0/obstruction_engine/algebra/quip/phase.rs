pub use crate::obstruction_engine::observables::quip::entropy::{
    entropy_change_rate, is_converging, magnitude_entropy, shannon,
};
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
    fn local_scale(values: &[f64]) -> f64 {
        values
            .iter()
            .copied()
            .filter(|x| x.is_finite())
            .map(f64::abs)
            .fold(1.0, f64::max)
    }

    fn sign_with_tolerance(delta: f64, epsilon: f64) -> i8 {
        if delta > epsilon {
            1
        } else if delta < -epsilon {
            -1
        } else {
            0
        }
    }

    pub fn detect_phase(&self, history: &[f64]) -> QuipPhase {
        if history.len() < 2 {
            return QuipPhase::Unobserved;
        }

        let n = history.len();
        let history_scale = Self::local_scale(history);

        // Check for recent spike
        let last_delta = (history[n - 1] - history[n - 2]).abs();
        if last_delta > self.spike_threshold * history_scale {
            return QuipPhase::Disrupted;
        }

        // Check for sign oscillation in recent deltas
        let deltas: Vec<f64> = history.windows(2).map(|w| w[1] - w[0]).collect();
        if deltas.len() >= self.oscillation_threshold {
            let recent = &deltas[deltas.len() - self.oscillation_threshold..];
            let delta_scale = Self::local_scale(recent);
            let epsilon = (self.plateau_threshold * delta_scale).max(f64::EPSILON * 16.0);
            let signs: Vec<i8> = recent
                .iter()
                .map(|&delta| Self::sign_with_tolerance(delta, epsilon))
                .collect();
            let sign_changes = signs
                .windows(2)
                .filter(|w| w[0] != 0 && w[1] != 0 && w[0] != w[1])
                .count();
            if sign_changes >= self.oscillation_threshold - 1 {
                return QuipPhase::SignOscillating;
            }
        }

        // Check for plateau (low variance in recent window)
        if history.len() >= self.plateau_window {
            let window = &history[history.len() - self.plateau_window..];
            let window_scale = Self::local_scale(window);
            let mean = window.iter().sum::<f64>() / window.len() as f64;
            let variance =
                window.iter().map(|x| (x - mean).powi(2)).sum::<f64>() / window.len() as f64;
            let plateau_variance_threshold = (self.plateau_threshold * window_scale).powi(2);
            let window_delta = window[window.len() - 1] - window[0];

            if variance < plateau_variance_threshold {
                if window_delta < -(self.plateau_threshold * window_scale) {
                    return QuipPhase::Crystallizing;
                }
                return QuipPhase::Exploring;
            }
        }

        // Check if entropy is monotonically decreasing recently
        if deltas.len() >= 3 {
            let recent_deltas = &deltas[deltas.len().saturating_sub(3)..];
            let delta_scale = Self::local_scale(recent_deltas);
            let epsilon = (self.plateau_threshold * delta_scale).max(f64::EPSILON * 16.0);
            if recent_deltas.iter().all(|&d| d < -epsilon) {
                return QuipPhase::Crystallizing;
            }
        }

        QuipPhase::Exploring
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_entropy_tracker_default() {
        let tracker = EntropyTracker::default();
        assert_eq!(tracker.plateau_window, 5);
        assert!((tracker.plateau_threshold - 0.05).abs() < 1e-10);
        assert!((tracker.spike_threshold - 0.5).abs() < 1e-10);
        assert_eq!(tracker.oscillation_threshold, 4);
    }

    #[test]
    fn test_detect_phase_unobserved() {
        let tracker = EntropyTracker::default();
        let history = vec![];
        assert_eq!(tracker.detect_phase(&history), QuipPhase::Unobserved);

        let history = vec![1.0];
        assert_eq!(tracker.detect_phase(&history), QuipPhase::Unobserved);
    }

    #[test]
    fn test_detect_phase_disrupted() {
        let tracker = EntropyTracker::default();
        let history = vec![1.0, 1.0, 3.0];
        assert_eq!(tracker.detect_phase(&history), QuipPhase::Disrupted);
    }

    #[test]
    fn test_detect_phase_crystallizing_decreasing() {
        let tracker = EntropyTracker::default();
        let history = vec![2.0, 1.8, 1.6, 1.4, 1.2];
        assert_eq!(tracker.detect_phase(&history), QuipPhase::Crystallizing);
    }

    #[test]
    fn test_detect_phase_crystallizing_plateau() {
        let tracker = EntropyTracker::default();
        // Provide a window that has an overall negative drift but small variance
        let history = vec![2.0, 1.1, 1.0, 1.0, 1.0, 1.0];
        let phase = tracker.detect_phase(&history);
        assert_eq!(phase, QuipPhase::Crystallizing);
    }

    #[test]
    fn test_detect_phase_sign_oscillating() {
        let tracker = EntropyTracker::default();
        let history = vec![1.0, 1.2, 1.0, 1.2, 1.0, 1.2];
        assert_eq!(tracker.detect_phase(&history), QuipPhase::SignOscillating);
    }

    #[test]
    fn test_detect_phase_exploring() {
        let tracker = EntropyTracker::default();
        let history = vec![1.0, 1.1, 1.15, 1.2, 1.1];
        assert_eq!(tracker.detect_phase(&history), QuipPhase::Exploring);
    }

    #[test]
    fn test_plateau_uses_recent_window_not_global_start() {
        let tracker = EntropyTracker::default();
        let history = vec![10.0, 1.00, 1.01, 1.02, 1.01, 1.02];
        assert_eq!(tracker.detect_phase(&history), QuipPhase::Exploring);
    }

    #[test]
    fn test_small_noise_does_not_trigger_sign_oscillation() {
        let tracker = EntropyTracker::default();
        let history = vec![1.0, 1.00001, 0.99999, 1.00001, 0.99999, 1.00000];
        assert_ne!(tracker.detect_phase(&history), QuipPhase::SignOscillating);
    }

    #[test]
    fn test_quip_phase_equality() {
        assert_eq!(QuipPhase::Unobserved, QuipPhase::Unobserved);
        assert_ne!(QuipPhase::Exploring, QuipPhase::Crystallizing);
    }

    #[test]
    fn test_shannon_entropy_canonical() {
        let probs = vec![0.5, 0.5];
        let entropy = shannon(&probs);
        let expected = 2.0_f64.ln();
        assert!((entropy - expected).abs() < 1e-10);
    }

    #[test]
    fn test_is_converging() {
        let history = vec![2.0, 1.8, 1.6, 1.4];
        assert!(is_converging(&history, 0.3, 3));

        let history = vec![1.0, 1.2, 1.4, 1.6];
        assert!(!is_converging(&history, 0.1, 3));
    }
}
