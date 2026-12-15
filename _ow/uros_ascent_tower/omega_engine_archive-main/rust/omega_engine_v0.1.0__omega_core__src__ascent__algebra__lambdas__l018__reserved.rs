//! --- yaml
//! title: prob
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Probability Theory
//! substrate: Rust
//! ---
//! # L018 — Probability Theory
//!
//! Probability spaces, distributions, and expected values.
//! The measure-theoretic foundation of randomness.
//! P: Ω → [0,1] with P(Ω)=1. Everything else derives from this.
//!
//! Tower bridges:
//!   down → l002 (integral = expectation), l015 (entropy = E[-log p])
//!   up   → l097/sbe (Born rule = quantum probability)

/// Probability distribution over a finite set. Validates Σpᵢ = 1.
#[derive(Debug, Clone)]
pub struct Distribution(pub Vec<f64>);

impl Distribution {
    pub fn new(weights: Vec<f64>) -> Option<Self> {
        let total: f64 = weights.iter().sum();
        if total <= 0.0 || weights.iter().any(|&w| w < 0.0) {
            return None;
        }
        Some(Self(weights.iter().map(|w| w / total).collect()))
    }

    pub fn uniform(n: usize) -> Self {
        Self(vec![1.0 / n as f64; n])
    }

    pub fn expectation<F: Fn(usize) -> f64>(&self, f: F) -> f64 {
        self.0.iter().enumerate().map(|(i, &p)| p * f(i)).sum()
    }

    pub fn variance<F: Fn(usize) -> f64 + Copy>(&self, f: F) -> f64 {
        let mean = self.expectation(f);
        self.expectation(move |i| (f(i) - mean).powi(2))
    }

    /// Shannon entropy H(p) = -Σ pᵢ log pᵢ
    pub fn entropy(&self) -> f64 {
        -self
            .0
            .iter()
            .filter(|&&p| p > 0.0)
            .map(|&p| p * p.ln())
            .sum::<f64>()
    }
}

// continuous distributions: EXTRACTED to l018_1/normal.rs (Tower audit repair).
pub use crate::ascent::algebra::lambdas::l018_1::normal::{normal_cdf, normal_pdf};

// Bayesian inference: EXTRACTED to l018_2/bayes.rs (Tower audit repair).
pub use crate::ascent::algebra::lambdas::l018_2::bayes::{bayes, total_probability};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_distribution_normalizes() {
        let d = Distribution::new(vec![1.0, 2.0, 3.0]).unwrap();
        let total: f64 = d.0.iter().sum();
        assert!((total - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_uniform_entropy() {
        // H(uniform over 4) = ln(4)
        let d = Distribution::uniform(4);
        assert!((d.entropy() - (4.0_f64).ln()).abs() < 1e-10);
    }

    #[test]
    fn test_bayes() {
        // Classic test: P(disease|positive) with 1% prevalence, 99% sensitivity, 5% FP
        let posterior = bayes(0.01, 0.99, total_probability(&[0.99, 0.05], &[0.01, 0.99]));
        assert!((posterior - 0.1667).abs() < 0.001);
    }
}
