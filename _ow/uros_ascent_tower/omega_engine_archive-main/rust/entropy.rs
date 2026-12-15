// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__quip__entropy.rs bytes=4708 sha256=99d6ee3e0f4a5d91d4264b01eb43dba5fe82bf6cf838ad3e6bd33ab9d3b408c1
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__quip__entropy.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l015__entropy.rs bytes=3875 sha256=8b057dc56ad6d5736b02208f0c7b364d92b87b7835cec452bd8ca09b2bd7a4ba
//! # Entropy — Information Theory Primitive
//!
//! Entropy measures the "amount of uncertainty" or "number of open coboundaries"
//! in a distribution. The canonical measure of how far a system is from Diamond.
//!
//! **Connection to the Tower:**
//! - Shannon entropy H(p) = -Σ pᵢ log pᵢ  →  l010/summ.rs
//! - Von Neumann entropy S(ρ) = -Tr(ρ log ρ) →  l097/sbe/density_matrix.rs
//! - Differential entropy h(X) = -∫ p(x) log p(x) dx  →  l002/integral.rs
//! - Rényi entropy H_α(p) = (1/1-α) log Σ pᵢᵅ
//! - KL divergence D_KL(p‖q) = Σ pᵢ log(pᵢ/qᵢ)
//!
//! **Diamond = entropy 0. Coal = entropy > 0. The ℓ¹ norm bounds entropy below.**

/// Shannon entropy: H(p) = -Σ pᵢ log pᵢ (nats).
/// Normalizes the distribution first.
pub fn shannon(probs: &[f64]) -> f64 {
    let total: f64 = probs.iter().sum();
    if total < 1e-15 {
        return 0.0;
    }
    -probs
        .iter()
        .map(|&p| {
            let q = p / total;
            if q > 1e-15 {
                q * q.ln()
            } else {
                0.0
            }
        })
        .sum::<f64>()
}

/// Rényi entropy of order α: H_α(p) = (1/(1-α)) log Σ pᵢᵅ.
/// α=1 limit → Shannon. α=2 → collision entropy. α=∞ → min-entropy.
pub fn renyi(probs: &[f64], alpha: f64) -> f64 {
    assert!(
        alpha > 0.0 && (alpha - 1.0).abs() > 1e-10,
        "use shannon() for α=1"
    );
    let total: f64 = probs.iter().sum();
    let sum: f64 = probs.iter().map(|&p| (p / total).powf(alpha)).sum();
    sum.ln() / (1.0 - alpha)
}

/// KL divergence: D_KL(p ‖ q) = Σ pᵢ log(pᵢ/qᵢ). Not symmetric.
/// Returns f64::INFINITY if q has a zero where p is nonzero.
pub fn kl_divergence(p: &[f64], q: &[f64]) -> f64 {
    assert_eq!(p.len(), q.len());
    p.iter()
        .zip(q)
        .map(|(&pi, &qi)| {
            if pi < 1e-15 {
                0.0
            } else if qi < 1e-15 {
                f64::INFINITY
            } else {
                pi * (pi / qi).ln()
            }
        })
        .sum()
}

/// JS divergence (symmetric): JSD(p,q) = ½ KL(p‖m) + ½ KL(q‖m) where m = (p+q)/2.
/// Bounded: 0 ≤ JSD ≤ ln(2). Square root is a metric.
pub fn js_divergence(p: &[f64], q: &[f64]) -> f64 {
    let m: Vec<f64> = p.iter().zip(q).map(|(a, b)| (a + b) / 2.0).collect();
    (kl_divergence(p, &m) + kl_divergence(q, &m)) / 2.0
}

/// Entropy rate of change: dH/dt from a history of entropy values.
pub fn entropy_rate(history: &[f64]) -> Option<f64> {
    if history.len() < 2 {
        return None;
    }
    let n = history.len();
    Some(history[n - 1] - history[n - 2])
}

/// Is the entropy trajectory converging? Monotone decrease in recent window.
pub fn is_converging(history: &[f64], window: usize) -> bool {
    if history.len() < window {
        return false;
    }
    let recent = &history[history.len() - window..];
    recent.windows(2).all(|w| w[1] <= w[0])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_shannon_uniform() {
        // Uniform over 4: H = ln(4)
        let h = shannon(&[0.25, 0.25, 0.25, 0.25]);
        assert!((h - (4.0_f64).ln()).abs() < 1e-10);
    }

    #[test]
    fn test_shannon_zero_for_certain() {
        // Certain event: H = 0 → Diamond state
        let h = shannon(&[1.0, 0.0, 0.0]);
        assert!(h.abs() < 1e-10);
    }

    #[test]
    fn test_kl_zero_for_identical() {
        let p = vec![0.5, 0.3, 0.2];
        assert!(kl_divergence(&p, &p) < 1e-10);
    }

    #[test]
    fn test_js_symmetric() {
        let p = vec![0.5, 0.5];
        let q = vec![0.3, 0.7];
        let d1 = js_divergence(&p, &q);
        let d2 = js_divergence(&q, &p);
        assert!((d1 - d2).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l015__entropy.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__entropy.rs bytes=2411 sha256=c13bd777273e9613aa86cf8cfd1d26f55f77fb49f43fc243770b526ccc2aeae1

pub fn shannon(probs: &[f64]) -> f64 {
    let total: f64 = probs.iter().sum();
    if total < 1e-15 {
        return 0.0;
    }
    -probs
        .iter()
        .map(|&p| {
            let q = p / total;
            if q > 1e-15 {
                q * q.ln()
            } else {
                0.0
            }
        })
        .sum::<f64>()
}

pub fn renyi(probs: &[f64], alpha: f64) -> f64 {
    assert!(
        alpha > 0.0 && (alpha - 1.0).abs() > 1e-10,
        "use shannon() for α=1"
    );
    let total: f64 = probs.iter().sum();
    let sum: f64 = probs.iter().map(|&p| (p / total).powf(alpha)).sum();
    sum.ln() / (1.0 - alpha)
}

pub fn kl_divergence(p: &[f64], q: &[f64]) -> f64 {
    assert_eq!(p.len(), q.len());
    p.iter()
        .zip(q)
        .map(|(&pi, &qi)| {
            if pi < 1e-15 {
                0.0
            } else if qi < 1e-15 {
                f64::INFINITY
            } else {
                pi * (pi / qi).ln()
            }
        })
        .sum()
}

pub fn js_divergence(p: &[f64], q: &[f64]) -> f64 {
    let m: Vec<f64> = p.iter().zip(q).map(|(a, b)| (a + b) / 2.0).collect();
    (kl_divergence(p, &m) + kl_divergence(q, &m)) / 2.0
}

pub fn entropy_rate(history: &[f64]) -> Option<f64> {
    if history.len() < 2 {
        return None;
    }
    let n = history.len();
    Some(history[n - 1] - history[n - 2])
}

pub fn is_converging(history: &[f64], window: usize) -> bool {
    if history.len() < window {
        return false;
    }
    let recent = &history[history.len() - window..];
    recent.windows(2).all(|w| w[1] <= w[0])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_shannon_uniform() {
        let h = shannon(&[0.25, 0.25, 0.25, 0.25]);
        assert!((h - (4.0_f64).ln()).abs() < 1e-10);
    }

    #[test]
    fn test_shannon_zero_for_certain() {
        let h = shannon(&[1.0, 0.0, 0.0]);
        assert!(h.abs() < 1e-10);
    }

    #[test]
    fn test_kl_zero_for_identical() {
        let p = vec![0.5, 0.3, 0.2];
        assert!(kl_divergence(&p, &p) < 1e-10);
    }

    #[test]
    fn test_js_symmetric() {
        let p = vec![0.5, 0.5];
        let q = vec![0.3, 0.7];
        let d1 = js_divergence(&p, &q);
        let d2 = js_divergence(&q, &p);
        assert!((d1 - d2).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__entropy.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__observables__quip__entropy.rs bytes=1450 sha256=b10cf8e7ef5dfe0a05290790798efa6c5bf234d1e8008cc32bc01f1bd2a41b4b
pub fn shannon(probabilities: &[f64]) -> f64 {
    let total: f64 = probabilities.iter().sum();
    if total <= f64::EPSILON {
        return 0.0;
    }

    probabilities
        .iter()
        .filter_map(|&p| {
            if !p.is_finite() || p < 0.0 {
                return None;
            }
            let q = p / total;
            if q > 0.0 {
                Some(-q * q.ln())
            } else {
                Some(0.0)
            }
        })
        .sum()
}

pub fn magnitude_entropy(weights: &[f64]) -> f64 {
    let total: f64 = weights.iter().map(|w| w.abs()).sum();
    if total <= f64::EPSILON {
        return 0.0;
    }

    weights
        .iter()
        .filter(|w| w.is_finite())
        .map(|weight| {
            let p = weight.abs() / total;
            if p > 0.0 {
                -p * p.ln()
            } else {
                0.0
            }
        })
        .sum()
}

pub fn entropy_change_rate(history: &[f64]) -> f64 {
    if history.len() < 2 {
        0.0
    } else {
        history[history.len() - 1] - history[history.len() - 2]
    }
}

pub fn is_converging(history: &[f64], tolerance: f64, window: usize) -> bool {
    if history.len() < 2 {
        return true;
    }

    let w = window.min(history.len() - 1);
    history[history.len() - w - 1..]
        .windows(2)
        .all(|pair| (pair[1] - pair[0]).abs() <= tolerance)
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__observables__quip__entropy.rs
