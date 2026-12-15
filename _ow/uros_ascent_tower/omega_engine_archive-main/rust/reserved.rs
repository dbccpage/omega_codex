// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l019__reserved.rs bytes=3260 sha256=a80a3623ea2b38674bb51d48f0dbba007ca0cc9b3ec56983a9256d53051aff2f
//! --- yaml
//! title: stochastic
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Stochastic Processes
//! substrate: Rust
//! ---
//! # L019 — Stochastic Processes
//!
//! Time-indexed random variables: Markov chains, random walks, martingales.
//! The Tower uses Markov chains for state transitions in the reasoning trajectory.
//!
//! Tower bridges:
//!   down → l018 (probability), l005 (SDE = stochastic diff equation)
//!   up   → l021 (topology of path spaces), l049 (ODE → SDE)

/// Markov chain: transition matrix P where Pᵢⱼ = P(state j | state i).
#[derive(Debug, Clone)]
pub struct MarkovChain {
    pub transition: Vec<Vec<f64>>,
    pub n_states: usize,
}

impl MarkovChain {
    pub fn new(transition: Vec<Vec<f64>>) -> Self {
        let n = transition.len();
        Self {
            transition,
            n_states: n,
        }
    }

    /// Apply one step: π₁ = π₀ · P.
    pub fn step(&self, state: &[f64]) -> Vec<f64> {
        let n = self.n_states;
        (0..n)
            .map(|j| (0..n).map(|i| state[i] * self.transition[i][j]).sum())
            .collect()
    }

    /// Stationary distribution: π such that π·P = π. Power iteration.
    pub fn stationary(&self, tol: f64, max_iter: u32) -> Vec<f64> {
        let n = self.n_states;
        let mut pi = vec![1.0 / n as f64; n];
        for _ in 0..max_iter {
            let new = self.step(&pi);
            let diff: f64 = pi.iter().zip(&new).map(|(a, b)| (a - b).abs()).sum();
            pi = new;
            if diff < tol {
                break;
            }
        }
        pi
    }

    /// Mixing time estimate: steps until total variation distance < ε from stationary.
    pub fn mixing_time(&self, eps: f64) -> u32 {
        let stat = self.stationary(1e-12, 10000);
        let n = self.n_states;
        let mut pi = vec![1.0; n]; // start from state 0 (one-hot)
        pi.iter_mut().for_each(|x| *x = 0.0);
        pi[0] = 1.0;
        for t in 0..10000u32 {
            pi = self.step(&pi);
            let tv: f64 = pi
                .iter()
                .zip(&stat)
                .map(|(a, b)| (a - b).abs())
                .sum::<f64>()
                / 2.0;
            if tv < eps {
                return t;
            }
        }
        10000
    }
}

// random walks: EXTRACTED to l019_1/random_walk.rs (Tower audit repair).
pub use crate::ascent::algebra::lambdas::l019_1::random_walk::{
    random_walk_mean, random_walk_variance,
};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_markov_stationary() {
        // 2-state chain: [[0.9,0.1],[0.2,0.8]]
        // Stationary: π = [2/3, 1/3]
        let mc = MarkovChain::new(vec![vec![0.9, 0.1], vec![0.2, 0.8]]);
        let stat = mc.stationary(1e-10, 1000);
        assert!((stat[0] - 2.0 / 3.0).abs() < 1e-6);
        assert!((stat[1] - 1.0 / 3.0).abs() < 1e-6);
    }

    #[test]
    fn test_symmetric_walk() {
        // Symmetric walk p=0.5: mean=0, variance=n
        assert!((random_walk_mean(0.5, 100) - 0.0).abs() < 1e-10);
        assert!((random_walk_variance(0.5, 100) - 100.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l019__reserved.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l018__reserved.rs bytes=2701 sha256=ed779855d9ba932a24e51d678e0ac76074ec03f69a443ffb601ae8a1173717c2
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l018__reserved.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l020__reserved.rs bytes=2021 sha256=83d94835963457c719d254d317a928012215d75ab06c8294b4141cbd9c18dd7e
//! --- yaml
//! title: setlogic
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Set Theory & Logic
//! substrate: Rust
//! ---
//! # L020 — Set Theory & Logic (re-exports)
//!
//! L020 is the Tower entry point for set-theoretic and logical primitives.
//! Type definitions (`Prop`, `Heyting`) live in ontology (they are constants,
//! not composable functors). This module re-exports them for Tower consumers.
//!
//! **Audit note:** Lambdas are composable operators (functors), not struct/enum
//! definitions. `Prop` and `Heyting` moved to `ascent/theory/ontology/heyting.rs`.
//! Finite set operations live in `l020_1/sets.rs`.
//!
//! Tower bridges:
//!   down → nothing (ground)
//!   up   → l003 (ordering = partial order on sets), l021 (topology on sets)

// Type definitions re-exported from ontology (not Lambda content — they are constants, not functors).
pub use crate::ascent::algebra::lambdas::l000_1::heyting::{Heyting, Prop};

// finite sets: EXTRACTED to l020_1/sets.rs (Tower audit repair).
pub use crate::ascent::algebra::lambdas::l020_1::sets::{
    is_subset, power_set, set_diff, set_intersect, set_union,
};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_prop_de_morgan() {
        // ¬(A ∧ B) ↔ ¬A ∨ ¬B
        let p = |a: bool, b: bool| {
            let a = Prop(a);
            let b = Prop(b);
            a.and(b).not().iff(a.not().or(b.not()))
        };
        assert!(p(true, true).is_true());
        assert!(p(true, false).is_true());
        assert!(p(false, false).is_true());
    }

    #[test]
    fn test_heyting_reexport() {
        // Re-exported from ontology — verify it works through Lambda path
        assert_eq!(Heyting::Diamond.implies(Heyting::Coal), Heyting::Coal);
        assert_eq!(Heyting::Coal.implies(Heyting::Diamond), Heyting::Diamond);
    }

    #[test]
    fn test_power_set_size() {
        assert_eq!(power_set(3).len(), 8); // 2³=8
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l020__reserved.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__reserved.rs bytes=1767 sha256=b22b3fc90c87c121d6e186013aea4203591419a6bc79ac47f9ac1fca5f81bb83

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

    pub fn entropy(&self) -> f64 {
        -self
            .0
            .iter()
            .filter(|&&p| p > 0.0)
            .map(|&p| p * p.ln())
            .sum::<f64>()
    }
}

pub use crate::ascent::algebra::lambdas::l018_1::normal::{normal_cdf, normal_pdf};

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
        let d = Distribution::uniform(4);
        assert!((d.entropy() - (4.0_f64).ln()).abs() < 1e-10);
    }

    #[test]
    fn test_bayes() {
        let posterior = bayes(0.01, 0.99, total_probability(&[0.99, 0.05], &[0.01, 0.99]));
        assert!((posterior - 0.1667).abs() < 0.001);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__reserved.rs
