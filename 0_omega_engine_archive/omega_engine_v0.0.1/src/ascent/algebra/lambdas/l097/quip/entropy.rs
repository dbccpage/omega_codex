//! QUIP Entropy Phase Detection — routing layer over canonical entropy.
//!
//! General entropy primitives live at:
//!   `crate::ascent::algebra::lambdas::l015::entropy` (Shannon, Rényi, KL, JS)
//!
//! This module adds QUIP-specific phase classification:
//! entropy trajectory → `QuipPhase` → routing decision in the Forge.

pub use crate::ascent::algebra::lambdas::l015::entropy::{entropy_rate, is_converging, shannon};

use serde::{Deserialize, Serialize};

// ============================================================================
// Phase classification
// ============================================================================

/// Phase of the QUIP state, classified from entropy history.
///
/// Phase transitions drive routing decisions:
/// - `Crystallizing` + Accept → Graduate
/// - `SignOscillating` → OrthonormalRotation strategy
/// - `Disrupted` → constraint injection
#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
pub enum QuipPhase {
    /// No measurements yet. Density matrix is pristine.
    Unobserved,
    /// Entropy is wandering (no clear pattern). Early exploration.
    Exploring,
    /// Entropy is decreasing or plateauing. Convergence approaching.
    Crystallizing,
    /// Entropy spiked suddenly. External perturbation or trap detected.
    Disrupted,
    /// Entropy alternates up/down. Sign problem oscillation pattern.
    SignOscillating,
}

// ============================================================================
// Entropy Tracker
// ============================================================================

/// Detects phase transitions in entropy history.
///
/// Classifies the current trajectory based on:
/// - Spike detection (sudden jumps)
/// - Oscillation detection (sign-alternating deltas)
/// - Plateau detection (low variance in window)
/// - Trend detection (monotonic decrease)
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EntropyTracker {
    /// Number of recent entries to consider for plateau detection.
    pub plateau_window: usize,
    /// Maximum variance within the window to declare a plateau.
    pub plateau_threshold: f64,
    /// Minimum single-step jump to declare a spike.
    pub spike_threshold: f64,
    /// Minimum number of sign-alternating deltas to declare oscillation.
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
    /// Classify the entropy trajectory into a QuipPhase.
    pub fn detect_phase(&self, history: &[f64]) -> QuipPhase {
        if history.len() < 2 {
            return QuipPhase::Unobserved;
        }

        let n = history.len();

        // Check for recent spike
        let last_delta = (history[n - 1] - history[n - 2]).abs();
        if last_delta > self.spike_threshold {
            return QuipPhase::Disrupted;
        }

        // Check for sign oscillation in recent deltas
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

        // Check for plateau (low variance in recent window)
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

        // Check if entropy is monotonically decreasing recently
        if deltas.len() >= 3 {
            let recent_deltas = &deltas[deltas.len().saturating_sub(3)..];
            if recent_deltas.iter().all(|&d| d < 0.0) {
                return QuipPhase::Crystallizing;
            }
        }

        QuipPhase::Exploring
    }
}
