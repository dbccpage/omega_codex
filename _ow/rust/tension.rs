// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l330__tension.rs bytes=4968 sha256=2f81db489390138c89c674ef651993558835872a6b8a7ec90be806bf5f42600a
//! # L330 — Tension Regulator (ℓ¹ Norm Balancing)
//!
//! The tension in a loom must be balanced: too tight and the threads snap,
//! too loose and the weave is sloppy. Mathematically, the Tension Regulator
//! is an ℓ¹ gradient flow on the composition space.
//!
//! ## Tension functional
//! ```text
//! T(comp) = Σ|wᵢ - w̄| where wᵢ are slot tensions and w̄ is the mean
//! ```
//! This is exactly the ℓ¹ deviation from the mean — the coboundary norm
//! of the composition measured against its centroid.
//!
//! ## Gradient flow
//! The regulator iteratively adjusts tensions toward the mean,
//! implementing ℓ¹ proximal gradient descent.
//!
//! ## Tower bridges
//! ```text
//! down → L326 (Warp), L327 (Weft)
//! up   → L332 (Selvedge), L334 (Invariant)
//! ```

use serde::{Deserialize, Serialize};

/// The tension state of a composition.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TensionState {
    /// Per-slot tensions.
    pub tensions: Vec<f64>,
    /// The ℓ¹ norm: T = Σ|wᵢ - w̄|.
    pub l1_norm: f64,
    /// Whether the state is balanced (norm below threshold).
    pub balanced: bool,
}

/// The Tension Regulator: T: Comp → ℝ≥0.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TensionRegulator {
    /// Balance threshold: below this ℓ¹ norm, the composition is balanced.
    pub threshold: f64,
    /// Step size for gradient flow.
    pub step_size: f64,
    /// Maximum number of regulation iterations.
    pub max_iterations: usize,
}

impl TensionRegulator {
    pub fn new(threshold: f64, step_size: f64, max_iterations: usize) -> Self {
        Self {
            threshold,
            step_size,
            max_iterations,
        }
    }

    /// Compute the ℓ¹ tension functional: T = Σ|wᵢ - w̄|.
    pub fn compute_tension(&self, tensions: &[f64]) -> f64 {
        if tensions.is_empty() {
            return 0.0;
        }
        let mean: f64 = tensions.iter().sum::<f64>() / tensions.len() as f64;
        tensions.iter().map(|w| (w - mean).abs()).sum()
    }

    /// Evaluate the tension state of a composition.
    pub fn evaluate(&self, tensions: &[f64]) -> TensionState {
        let l1_norm = self.compute_tension(tensions);
        TensionState {
            tensions: tensions.to_vec(),
            l1_norm,
            balanced: l1_norm <= self.threshold,
        }
    }

    /// Apply ℓ¹ proximal gradient descent to balance tensions.
    ///
    /// Each iteration moves each tension toward the mean by `step_size`.
    /// This implements the soft-thresholding (proximal) operator for ℓ¹.
    pub fn regulate(&self, tensions: &mut Vec<f64>) -> TensionState {
        for _ in 0..self.max_iterations {
            let norm = self.compute_tension(tensions);
            if norm <= self.threshold {
                break;
            }

            let mean: f64 = tensions.iter().sum::<f64>() / tensions.len() as f64;

            // Proximal ℓ¹ step: soft-threshold toward mean
            for w in tensions.iter_mut() {
                let diff = *w - mean;
                let shrunk = soft_threshold(diff, self.step_size);
                *w = mean + shrunk;
            }
        }

        self.evaluate(tensions)
    }
}

/// Soft-thresholding operator: prox_{λ||·||₁}(x) = sign(x) max(|x|-λ, 0).
fn soft_threshold(x: f64, lambda: f64) -> f64 {
    let magnitude = (x.abs() - lambda).max(0.0);
    x.signum() * magnitude
}

impl Default for TensionRegulator {
    fn default() -> Self {
        Self::new(0.1, 0.05, 100)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_balanced_tension() {
        let reg = TensionRegulator::default();
        let state = reg.evaluate(&[0.5, 0.5, 0.5]);
        assert!(state.balanced);
        assert_eq!(state.l1_norm, 0.0);
    }

    #[test]
    fn test_unbalanced_tension() {
        let reg = TensionRegulator::default();
        let state = reg.evaluate(&[0.1, 0.9, 0.5]);
        assert!(!state.balanced);
        assert!(state.l1_norm > 0.0);
    }

    #[test]
    fn test_regulation_converges() {
        let reg = TensionRegulator::new(0.01, 0.05, 200);
        let mut tensions = vec![0.1, 0.9, 0.5, 0.3, 0.8];
        let state = reg.regulate(&mut tensions);
        assert!(
            state.balanced,
            "ℓ¹ norm {} should be below 0.01",
            state.l1_norm
        );
    }

    #[test]
    fn test_soft_threshold() {
        assert_eq!(soft_threshold(0.5, 0.1), 0.4);
        assert_eq!(soft_threshold(-0.5, 0.1), -0.4);
        assert_eq!(soft_threshold(0.05, 0.1), 0.0); // Below threshold
    }

    #[test]
    fn test_empty_tensions() {
        let reg = TensionRegulator::default();
        assert_eq!(reg.compute_tension(&[]), 0.0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l330__tension.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__tension.rs bytes=3258 sha256=dde414a9766de7762fe2508d65b41b3338d99aa7c7f0bb20ecec8bb83e38c31d

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TensionState {
    pub tensions: Vec<f64>,
    pub l1_norm: f64,
    pub balanced: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TensionRegulator {
    pub threshold: f64,
    pub step_size: f64,
    pub max_iterations: usize,
}

impl TensionRegulator {
    pub fn new(threshold: f64, step_size: f64, max_iterations: usize) -> Self {
        Self {
            threshold,
            step_size,
            max_iterations,
        }
    }

    pub fn compute_tension(&self, tensions: &[f64]) -> f64 {
        if tensions.is_empty() {
            return 0.0;
        }
        let mean: f64 = tensions.iter().sum::<f64>() / tensions.len() as f64;
        tensions.iter().map(|w| (w - mean).abs()).sum()
    }

    pub fn evaluate(&self, tensions: &[f64]) -> TensionState {
        let l1_norm = self.compute_tension(tensions);
        TensionState {
            tensions: tensions.to_vec(),
            l1_norm,
            balanced: l1_norm <= self.threshold,
        }
    }

    pub fn regulate(&self, tensions: &mut Vec<f64>) -> TensionState {
        for _ in 0..self.max_iterations {
            let norm = self.compute_tension(tensions);
            if norm <= self.threshold {
                break;
            }

            let mean: f64 = tensions.iter().sum::<f64>() / tensions.len() as f64;

            for w in tensions.iter_mut() {
                let diff = *w - mean;
                let shrunk = soft_threshold(diff, self.step_size);
                *w = mean + shrunk;
            }
        }

        self.evaluate(tensions)
    }
}

fn soft_threshold(x: f64, lambda: f64) -> f64 {
    let magnitude = (x.abs() - lambda).max(0.0);
    x.signum() * magnitude
}

impl Default for TensionRegulator {
    fn default() -> Self {
        Self::new(0.1, 0.05, 100)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_balanced_tension() {
        let reg = TensionRegulator::default();
        let state = reg.evaluate(&[0.5, 0.5, 0.5]);
        assert!(state.balanced);
        assert_eq!(state.l1_norm, 0.0);
    }

    #[test]
    fn test_unbalanced_tension() {
        let reg = TensionRegulator::default();
        let state = reg.evaluate(&[0.1, 0.9, 0.5]);
        assert!(!state.balanced);
        assert!(state.l1_norm > 0.0);
    }

    #[test]
    fn test_regulation_converges() {
        let reg = TensionRegulator::new(0.01, 0.05, 200);
        let mut tensions = vec![0.1, 0.9, 0.5, 0.3, 0.8];
        let state = reg.regulate(&mut tensions);
        assert!(
            state.balanced,
            "ℓ¹ norm {} should be below 0.01",
            state.l1_norm
        );
    }

    #[test]
    fn test_soft_threshold() {
        assert_eq!(soft_threshold(0.5, 0.1), 0.4);
        assert_eq!(soft_threshold(-0.5, 0.1), -0.4);
        assert_eq!(soft_threshold(0.05, 0.1), 0.0); // Below threshold
    }

    #[test]
    fn test_empty_tensions() {
        let reg = TensionRegulator::default();
        assert_eq!(reg.compute_tension(&[]), 0.0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__tension.rs
