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
