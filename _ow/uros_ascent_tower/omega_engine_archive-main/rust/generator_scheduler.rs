// --- begin source: omega_engine_v0.1.0__obstruction_engine__policies__generator_scheduler.rs bytes=13976 sha256=64558e8c4dda941453d9ea691b579cef4ebca78249fcffd7da161aa3c95525ec
//! Generator Scheduling via Bandit Optimization.
//!
//! It treats each generator as a bandit arm and biases proposal mass toward
//! generators with high effective Φ₁ variance. Under stated ranking assumptions,
//! this can support empirical proposal-efficiency gains.

// contract:declared
// family: stability
// role: Policy
// contract: GEN_SCHED_POLICY_001
// validation: VAL_GEN_SCHED_POLICY_001

use serde::{Deserialize, Serialize};

/// Tracks historical statistics for a specific generator to inform the bandit scheduler.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct GeneratorStats {
    pub mean_phi1: f64,
    pub var_phi1: f64,
    pub improvement_rate: f64,
    pub admissibility_rate: f64,
    pub samples: usize,
}

impl GeneratorStats {
    /// Validates that all fields are finite and within admissible ranges.
    ///
    /// Rates must be probabilities in [0, 1]. Variance must be non-negative.
    pub fn is_valid(&self) -> bool {
        self.mean_phi1.is_finite()
            && self.var_phi1.is_finite()
            && self.var_phi1 >= 0.0
            && self.improvement_rate.is_finite()
            && self.improvement_rate >= 0.0
            && self.improvement_rate <= 1.0
            && self.admissibility_rate.is_finite()
            && self.admissibility_rate >= 0.0
            && self.admissibility_rate <= 1.0
    }

    /// Checks if this generator has any empirical observations.
    pub fn has_observations(&self) -> bool {
        self.samples > 0
    }
}

/// Calculates the effective variance reward used by the scheduler.
///
/// σ²_eff = Var(Φ₁) · P(admissible) · P(improves)
///
/// This balances the raw variance of candidate proposals against their likelihood
/// to be mathematically admissible and practically improving.
pub fn effective_variance_reward(stats: &GeneratorStats) -> f64 {
    stats.var_phi1 * stats.admissibility_rate * stats.improvement_rate
}

/// Computes the softmax weights from a slice of rewards.
///
/// Handles edge cases:
/// - Empty input → empty output
/// - Invalid beta → uniform weights
/// - Non-finite rewards → treated as 0.0
/// - All-zero partition function → uniform weights
pub fn softmax_weights(rewards: &[f64], beta: f64) -> Vec<f64> {
    if rewards.is_empty() {
        return Vec::new();
    }

    if !beta.is_finite() || beta < 0.0 {
        let n = rewards.len();
        return vec![1.0 / n as f64; n];
    }

    let cleaned: Vec<f64> = rewards
        .iter()
        .map(|r| if r.is_finite() { *r } else { 0.0 })
        .collect();

    let max_r = cleaned
        .iter()
        .copied()
        .fold(f64::NEG_INFINITY, f64::max);

    let exps: Vec<f64> = cleaned
        .iter()
        .map(|r| ((r - max_r) * beta).exp())
        .collect();

    let z: f64 = exps.iter().sum();

    if !z.is_finite() || z <= 0.0 {
        let n = rewards.len();
        return vec![1.0 / n as f64; n];
    }

    exps.into_iter().map(|e| e / z).collect()
}

/// Applies an exploration floor to prevent generator collapse.
///
/// Each weight is mixed with a uniform component:
///   w ← (1 − ε)w + ε/n
///
/// This guarantees every generator is sampled with probability ≥ ε/n.
pub fn add_exploration_floor(weights: &mut [f64], epsilon: f64) {
    if weights.is_empty() {
        return;
    }

    let epsilon = if epsilon.is_finite() {
        epsilon.clamp(0.0, 1.0)
    } else {
        0.0
    };

    let n = weights.len() as f64;
    for w in weights.iter_mut() {
        *w = (1.0 - epsilon) * *w + epsilon / n;
    }
}

/// Renormalizes a weight vector to sum to 1.0.
///
/// If the sum is non-finite or zero, falls back to uniform.
pub fn normalize(weights: &mut [f64]) {
    if weights.is_empty() {
        return;
    }

    let z: f64 = weights.iter().sum();

    if !z.is_finite() || z <= 0.0 {
        let n = weights.len() as f64;
        for w in weights.iter_mut() {
            *w = 1.0 / n;
        }
        return;
    }

    for w in weights.iter_mut() {
        *w /= z;
    }
}

/// A structured artifact of the scheduling decision.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GeneratorSchedule {
    pub weights: Vec<f64>,
    pub rewards: Vec<f64>,
    pub beta: f64,
    pub epsilon: f64,
}

/// The Generator Scheduler using a Bandit Update Rule.
///
/// It treats each generator as a bandit arm and biases proposal mass toward
/// generators with high effective Φ₁ variance. Under the ranking assumptions
/// used in the formal efficiency theorem, this supports a positive efficiency
/// advantage.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GeneratorScheduler {
    pub beta: f64,
    pub epsilon: f64,
    pub cold_start_reward: f64,
}

impl GeneratorScheduler {
    pub fn new(beta: f64, epsilon: f64, cold_start_reward: f64) -> Self {
        Self { beta, epsilon, cold_start_reward }
    }

    /// Validates scheduler parameters.
    ///
    /// - `beta` must be finite and non-negative (softmax temperature inverse).
    /// - `epsilon` must be in [0, 1] (exploration floor fraction).
    pub fn validate(&self) -> Result<(), &'static str> {
        if !self.beta.is_finite() || self.beta < 0.0 {
            return Err("beta must be finite and nonnegative");
        }
        if !self.epsilon.is_finite() || self.epsilon < 0.0 || self.epsilon > 1.0 {
            return Err("epsilon must be in [0,1]");
        }
        if !self.cold_start_reward.is_finite() {
            return Err("cold_start_reward must be finite");
        }
        Ok(())
    }

    /// Computes the structured schedule containing mixture weights and computed rewards.
    ///
    /// Invalid stats are treated as zero-reward. Empty input returns an empty schedule.
    /// Weights are normalized to sum to 1.0 after exploration floor application.
    pub fn schedule(&self, stats: &[GeneratorStats]) -> Result<GeneratorSchedule, &'static str> {
        if stats.is_empty() {
            return Ok(GeneratorSchedule {
                weights: Vec::new(),
                rewards: Vec::new(),
                beta: self.beta,
                epsilon: self.epsilon,
            });
        }

        self.validate()?;

        let rewards: Vec<f64> = stats
            .iter()
            .map(|s| {
                if !s.has_observations() {
                    self.cold_start_reward
                } else if s.is_valid() {
                    effective_variance_reward(s)
                } else {
                    0.0
                }
            })
            .collect();

        let mut weights = softmax_weights(&rewards, self.beta);
        add_exploration_floor(&mut weights, self.epsilon);
        normalize(&mut weights);

        Ok(GeneratorSchedule {
            weights,
            rewards,
            beta: self.beta,
            epsilon: self.epsilon,
        })
    }

    /// Computes the optimized mixture weights directly (fallible).
    pub fn try_compute_weights(&self, stats: &[GeneratorStats]) -> Result<Vec<f64>, &'static str> {
        let schedule = self.schedule(stats)?;
        Ok(schedule.weights)
    }

    /// Computes the optimized mixture weights for the generators based on their stats.
    ///
    /// Falls back to uniform distribution on invalid scheduler parameters.
    pub fn compute_weights(&self, stats: &[GeneratorStats]) -> Vec<f64> {
        self.try_compute_weights(stats).unwrap_or_else(|_| {
            let n = stats.len();
            if n == 0 {
                Vec::new()
            } else {
                vec![1.0 / n as f64; n]
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_generator_scheduler() {
        let stats = vec![
            GeneratorStats {
                mean_phi1: 1.0,
                var_phi1: 10.0,
                improvement_rate: 0.8,
                admissibility_rate: 0.9,
                samples: 100,
            },
            GeneratorStats {
                mean_phi1: 1.0,
                var_phi1: 2.0,
                improvement_rate: 0.5,
                admissibility_rate: 0.5,
                samples: 100,
            },
        ];

        let scheduler = GeneratorScheduler::new(1.0, 0.1, 10.0);
        let weights = scheduler.compute_weights(&stats);

        assert_eq!(weights.len(), 2);
        // The first generator has much higher effective variance, so it should have a higher weight.
        assert!(weights[0] > weights[1]);

        // Epsilon floor guarantees weight is at least 0.05 (epsilon/n)
        assert!(weights[1] >= 0.05);
    }

    #[test]
    fn empty_stats_returns_empty_weights() {
        let scheduler = GeneratorScheduler::new(1.0, 0.1, 10.0);
        let weights = scheduler.compute_weights(&[]);
        assert!(weights.is_empty());
    }

    #[test]
    fn weights_sum_to_one() {
        let stats = vec![
            GeneratorStats {
                var_phi1: 1.0,
                improvement_rate: 1.0,
                admissibility_rate: 1.0,
                samples: 10,
                ..Default::default()
            },
            GeneratorStats {
                var_phi1: 2.0,
                improvement_rate: 1.0,
                admissibility_rate: 1.0,
                samples: 10,
                ..Default::default()
            },
        ];

        let scheduler = GeneratorScheduler::new(1.0, 0.1, 10.0);
        let weights = scheduler.compute_weights(&stats);

        let sum: f64 = weights.iter().sum();
        assert!(
            (sum - 1.0).abs() < 1e-9,
            "weights must sum to 1.0, got {sum}"
        );
    }

    #[test]
    fn invalid_stats_do_not_produce_nan_weights() {
        let stats = vec![
            GeneratorStats {
                var_phi1: f64::NAN,
                improvement_rate: 1.0,
                admissibility_rate: 1.0,
                samples: 10,
                ..Default::default()
            },
            GeneratorStats {
                var_phi1: 1.0,
                improvement_rate: 1.0,
                admissibility_rate: 1.0,
                samples: 10,
                ..Default::default()
            },
        ];

        let scheduler = GeneratorScheduler::new(1.0, 0.1, 10.0);
        let weights = scheduler.compute_weights(&stats);

        assert!(weights.iter().all(|w| w.is_finite()));
    }

    #[test]
    fn invalid_scheduler_returns_error() {
        let scheduler = GeneratorScheduler::new(f64::NAN, -10.0, 10.0);
        let stats = vec![GeneratorStats { samples: 10, ..Default::default() }];
        
        assert!(scheduler.try_compute_weights(&stats).is_err());
        
        let fallback_weights = scheduler.compute_weights(&stats);
        assert_eq!(fallback_weights, vec![1.0]);
    }

    #[test]
    fn stats_validation() {
        let valid = GeneratorStats {
            mean_phi1: 1.0,
            var_phi1: 2.0,
            improvement_rate: 0.5,
            admissibility_rate: 0.8,
            samples: 10,
        };
        assert!(valid.is_valid());

        let bad_var = GeneratorStats {
            var_phi1: -1.0,
            ..Default::default()
        };
        assert!(!bad_var.is_valid());

        let bad_rate = GeneratorStats {
            improvement_rate: 1.5,
            ..Default::default()
        };
        assert!(!bad_rate.is_valid());

        let nan_mean = GeneratorStats {
            mean_phi1: f64::NAN,
            ..Default::default()
        };
        assert!(!nan_mean.is_valid());
    }

    #[test]
    fn softmax_empty_returns_empty() {
        let w = softmax_weights(&[], 1.0);
        assert!(w.is_empty());
    }

    #[test]
    fn softmax_nan_beta_returns_uniform() {
        let w = softmax_weights(&[1.0, 2.0, 3.0], f64::NAN);
        assert_eq!(w.len(), 3);
        for &v in &w {
            assert!((v - 1.0 / 3.0).abs() < 1e-12);
        }
    }

    #[test]
    fn normalize_empty_is_noop() {
        let mut weights: Vec<f64> = vec![];
        normalize(&mut weights);
        assert!(weights.is_empty());
    }

    #[test]
    fn all_zero_rewards_are_uniform() {
        let stats = vec![
            GeneratorStats { samples: 10, ..Default::default() }, 
            GeneratorStats { samples: 10, ..Default::default() }
        ];
        let scheduler = GeneratorScheduler::new(1.0, 0.1, 0.0);
        let weights = scheduler.compute_weights(&stats);

        assert!((weights[0] - 0.5).abs() < 1e-12);
        assert!((weights[1] - 0.5).abs() < 1e-12);
    }

    #[test]
    fn exploration_floor_applies_to_all_weights() {
        let stats = vec![
            GeneratorStats {
                var_phi1: 1000.0,
                improvement_rate: 1.0,
                admissibility_rate: 1.0,
                samples: 100,
                ..Default::default()
            },
            GeneratorStats {
                var_phi1: 0.0,
                improvement_rate: 0.0,
                admissibility_rate: 0.0,
                samples: 100,
                ..Default::default()
            },
            GeneratorStats {
                var_phi1: 0.0,
                improvement_rate: 0.0,
                admissibility_rate: 0.0,
                samples: 100,
                ..Default::default()
            },
        ];

        let scheduler = GeneratorScheduler::new(10.0, 0.3, 0.0);
        let weights = scheduler.compute_weights(&stats);

        let floor = 0.3 / 3.0;
        assert!(weights.iter().all(|w| *w >= floor - 1e-12));
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__policies__generator_scheduler.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__searches__generator_scheduler.rs bytes=13701 sha256=8eb8ad6fc3c758772015ccb774e5c2d5025a9d3f35573ff52c1dbab8790f5e74
//! Generator Scheduling via Bandit Optimization.
//!
//! It treats each generator as a bandit arm and biases proposal mass toward
//! generators with high effective Φ₁ variance. Under the ranking assumptions
//! used in the formal efficiency theorem, this supports a positive efficiency
//! advantage.

use serde::{Deserialize, Serialize};

/// Tracks historical statistics for a specific generator to inform the bandit scheduler.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct GeneratorStats {
    pub mean_phi1: f64,
    pub var_phi1: f64,
    pub improvement_rate: f64,
    pub admissibility_rate: f64,
    pub samples: usize,
}

impl GeneratorStats {
    /// Validates that all fields are finite and within admissible ranges.
    ///
    /// Rates must be probabilities in [0, 1]. Variance must be non-negative.
    pub fn is_valid(&self) -> bool {
        self.mean_phi1.is_finite()
            && self.var_phi1.is_finite()
            && self.var_phi1 >= 0.0
            && self.improvement_rate.is_finite()
            && self.improvement_rate >= 0.0
            && self.improvement_rate <= 1.0
            && self.admissibility_rate.is_finite()
            && self.admissibility_rate >= 0.0
            && self.admissibility_rate <= 1.0
    }

    /// Checks if this generator has any empirical observations.
    pub fn has_observations(&self) -> bool {
        self.samples > 0
    }
}

/// Calculates the effective variance reward used by the scheduler.
///
/// σ²_eff = Var(Φ₁) · P(admissible) · P(improves)
///
/// This balances the raw variance of candidate proposals against their likelihood
/// to be mathematically admissible and practically improving.
pub fn effective_variance_reward(stats: &GeneratorStats) -> f64 {
    stats.var_phi1 * stats.admissibility_rate * stats.improvement_rate
}

/// Computes the softmax weights from a slice of rewards.
///
/// Handles edge cases:
/// - Empty input → empty output
/// - Invalid beta → uniform weights
/// - Non-finite rewards → treated as 0.0
/// - All-zero partition function → uniform weights
pub fn softmax_weights(rewards: &[f64], beta: f64) -> Vec<f64> {
    if rewards.is_empty() {
        return Vec::new();
    }

    if !beta.is_finite() || beta < 0.0 {
        let n = rewards.len();
        return vec![1.0 / n as f64; n];
    }

    let cleaned: Vec<f64> = rewards
        .iter()
        .map(|r| if r.is_finite() { *r } else { 0.0 })
        .collect();

    let max_r = cleaned
        .iter()
        .copied()
        .fold(f64::NEG_INFINITY, f64::max);

    let exps: Vec<f64> = cleaned
        .iter()
        .map(|r| ((r - max_r) * beta).exp())
        .collect();

    let z: f64 = exps.iter().sum();

    if !z.is_finite() || z <= 0.0 {
        let n = rewards.len();
        return vec![1.0 / n as f64; n];
    }

    exps.into_iter().map(|e| e / z).collect()
}

/// Applies an exploration floor to prevent generator collapse.
///
/// Each weight is mixed with a uniform component:
///   w ← (1 − ε)w + ε/n
///
/// This guarantees every generator is sampled with probability ≥ ε/n.
pub fn add_exploration_floor(weights: &mut [f64], epsilon: f64) {
    let n = weights.len() as f64;
    for w in weights.iter_mut() {
        *w = (1.0 - epsilon) * *w + epsilon / n;
    }
}

/// Renormalizes a weight vector to sum to 1.0.
///
/// If the sum is non-finite or zero, falls back to uniform.
pub fn normalize(weights: &mut [f64]) {
    if weights.is_empty() {
        return;
    }

    let z: f64 = weights.iter().sum();

    if !z.is_finite() || z <= 0.0 {
        let n = weights.len() as f64;
        for w in weights.iter_mut() {
            *w = 1.0 / n;
        }
        return;
    }

    for w in weights.iter_mut() {
        *w /= z;
    }
}

/// A structured artifact of the scheduling decision.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GeneratorSchedule {
    pub weights: Vec<f64>,
    pub rewards: Vec<f64>,
    pub beta: f64,
    pub epsilon: f64,
}

/// The Generator Scheduler using a Bandit Update Rule.
///
/// It treats each generator as a bandit arm and biases proposal mass toward
/// generators with high effective Φ₁ variance. Under the ranking assumptions
/// used in the formal efficiency theorem, this supports a positive efficiency
/// advantage.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GeneratorScheduler {
    pub beta: f64,
    pub epsilon: f64,
    pub cold_start_reward: f64,
}

impl GeneratorScheduler {
    pub fn new(beta: f64, epsilon: f64, cold_start_reward: f64) -> Self {
        Self { beta, epsilon, cold_start_reward }
    }

    /// Validates scheduler parameters.
    ///
    /// - `beta` must be finite and non-negative (softmax temperature inverse).
    /// - `epsilon` must be in [0, 1] (exploration floor fraction).
    pub fn validate(&self) -> Result<(), &'static str> {
        if !self.beta.is_finite() || self.beta < 0.0 {
            return Err("beta must be finite and nonnegative");
        }
        if !self.epsilon.is_finite() || self.epsilon < 0.0 || self.epsilon > 1.0 {
            return Err("epsilon must be in [0,1]");
        }
        if !self.cold_start_reward.is_finite() {
            return Err("cold_start_reward must be finite");
        }
        Ok(())
    }

    /// Computes the structured schedule containing mixture weights and computed rewards.
    ///
    /// Invalid stats are treated as zero-reward. Empty input returns an empty schedule.
    /// Weights are normalized to sum to 1.0 after exploration floor application.
    pub fn schedule(&self, stats: &[GeneratorStats]) -> Result<GeneratorSchedule, &'static str> {
        if stats.is_empty() {
            return Ok(GeneratorSchedule {
                weights: Vec::new(),
                rewards: Vec::new(),
                beta: self.beta,
                epsilon: self.epsilon,
            });
        }

        self.validate()?;

        let rewards: Vec<f64> = stats
            .iter()
            .map(|s| {
                if !s.has_observations() {
                    self.cold_start_reward
                } else if s.is_valid() {
                    effective_variance_reward(s)
                } else {
                    0.0
                }
            })
            .collect();

        let mut weights = softmax_weights(&rewards, self.beta);
        add_exploration_floor(&mut weights, self.epsilon);
        normalize(&mut weights);

        Ok(GeneratorSchedule {
            weights,
            rewards,
            beta: self.beta,
            epsilon: self.epsilon,
        })
    }

    /// Computes the optimized mixture weights directly (fallible).
    pub fn try_compute_weights(&self, stats: &[GeneratorStats]) -> Result<Vec<f64>, &'static str> {
        let schedule = self.schedule(stats)?;
        Ok(schedule.weights)
    }

    /// Computes the optimized mixture weights for the generators based on their stats.
    ///
    /// Falls back to uniform distribution on invalid scheduler parameters.
    pub fn compute_weights(&self, stats: &[GeneratorStats]) -> Vec<f64> {
        self.try_compute_weights(stats).unwrap_or_else(|_| {
            let n = stats.len();
            if n == 0 {
                Vec::new()
            } else {
                vec![1.0 / n as f64; n]
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_generator_scheduler() {
        let stats = vec![
            GeneratorStats {
                mean_phi1: 1.0,
                var_phi1: 10.0,
                improvement_rate: 0.8,
                admissibility_rate: 0.9,
                samples: 100,
            },
            GeneratorStats {
                mean_phi1: 1.0,
                var_phi1: 2.0,
                improvement_rate: 0.5,
                admissibility_rate: 0.5,
                samples: 100,
            },
        ];

        let scheduler = GeneratorScheduler::new(1.0, 0.1, 10.0);
        let weights = scheduler.compute_weights(&stats);

        assert_eq!(weights.len(), 2);
        // The first generator has much higher effective variance, so it should have a higher weight.
        assert!(weights[0] > weights[1]);

        // Epsilon floor guarantees weight is at least 0.05 (epsilon/n)
        assert!(weights[1] >= 0.05);
    }

    #[test]
    fn empty_stats_returns_empty_weights() {
        let scheduler = GeneratorScheduler::new(1.0, 0.1, 10.0);
        let weights = scheduler.compute_weights(&[]);
        assert!(weights.is_empty());
    }

    #[test]
    fn weights_sum_to_one() {
        let stats = vec![
            GeneratorStats {
                var_phi1: 1.0,
                improvement_rate: 1.0,
                admissibility_rate: 1.0,
                samples: 10,
                ..Default::default()
            },
            GeneratorStats {
                var_phi1: 2.0,
                improvement_rate: 1.0,
                admissibility_rate: 1.0,
                samples: 10,
                ..Default::default()
            },
        ];

        let scheduler = GeneratorScheduler::new(1.0, 0.1, 10.0);
        let weights = scheduler.compute_weights(&stats);

        let sum: f64 = weights.iter().sum();
        assert!(
            (sum - 1.0).abs() < 1e-9,
            "weights must sum to 1.0, got {sum}"
        );
    }

    #[test]
    fn invalid_stats_do_not_produce_nan_weights() {
        let stats = vec![
            GeneratorStats {
                var_phi1: f64::NAN,
                improvement_rate: 1.0,
                admissibility_rate: 1.0,
                samples: 10,
                ..Default::default()
            },
            GeneratorStats {
                var_phi1: 1.0,
                improvement_rate: 1.0,
                admissibility_rate: 1.0,
                samples: 10,
                ..Default::default()
            },
        ];

        let scheduler = GeneratorScheduler::new(1.0, 0.1, 10.0);
        let weights = scheduler.compute_weights(&stats);

        assert!(weights.iter().all(|w| w.is_finite()));
    }

    #[test]
    fn invalid_scheduler_returns_error() {
        let scheduler = GeneratorScheduler::new(f64::NAN, -10.0, 10.0);
        let stats = vec![GeneratorStats { samples: 10, ..Default::default() }];
        
        assert!(scheduler.try_compute_weights(&stats).is_err());
        
        let fallback_weights = scheduler.compute_weights(&stats);
        assert_eq!(fallback_weights, vec![1.0]);
    }

    #[test]
    fn stats_validation() {
        let valid = GeneratorStats {
            mean_phi1: 1.0,
            var_phi1: 2.0,
            improvement_rate: 0.5,
            admissibility_rate: 0.8,
            samples: 10,
        };
        assert!(valid.is_valid());

        let bad_var = GeneratorStats {
            var_phi1: -1.0,
            ..Default::default()
        };
        assert!(!bad_var.is_valid());

        let bad_rate = GeneratorStats {
            improvement_rate: 1.5,
            ..Default::default()
        };
        assert!(!bad_rate.is_valid());

        let nan_mean = GeneratorStats {
            mean_phi1: f64::NAN,
            ..Default::default()
        };
        assert!(!nan_mean.is_valid());
    }

    #[test]
    fn softmax_empty_returns_empty() {
        let w = softmax_weights(&[], 1.0);
        assert!(w.is_empty());
    }

    #[test]
    fn softmax_nan_beta_returns_uniform() {
        let w = softmax_weights(&[1.0, 2.0, 3.0], f64::NAN);
        assert_eq!(w.len(), 3);
        for &v in &w {
            assert!((v - 1.0 / 3.0).abs() < 1e-12);
        }
    }

    #[test]
    fn normalize_empty_is_noop() {
        let mut weights: Vec<f64> = vec![];
        normalize(&mut weights);
        assert!(weights.is_empty());
    }

    #[test]
    fn all_zero_rewards_are_uniform() {
        let stats = vec![
            GeneratorStats { samples: 10, ..Default::default() }, 
            GeneratorStats { samples: 10, ..Default::default() }
        ];
        let scheduler = GeneratorScheduler::new(1.0, 0.1, 0.0);
        let weights = scheduler.compute_weights(&stats);

        assert!((weights[0] - 0.5).abs() < 1e-12);
        assert!((weights[1] - 0.5).abs() < 1e-12);
    }

    #[test]
    fn exploration_floor_applies_to_all_weights() {
        let stats = vec![
            GeneratorStats {
                var_phi1: 1000.0,
                improvement_rate: 1.0,
                admissibility_rate: 1.0,
                samples: 100,
                ..Default::default()
            },
            GeneratorStats {
                var_phi1: 0.0,
                improvement_rate: 0.0,
                admissibility_rate: 0.0,
                samples: 100,
                ..Default::default()
            },
            GeneratorStats {
                var_phi1: 0.0,
                improvement_rate: 0.0,
                admissibility_rate: 0.0,
                samples: 100,
                ..Default::default()
            },
        ];

        let scheduler = GeneratorScheduler::new(10.0, 0.3, 0.0);
        let weights = scheduler.compute_weights(&stats);

        let floor = 0.3 / 3.0;
        assert!(weights.iter().all(|w| *w >= floor - 1e-12));
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__searches__generator_scheduler.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__runtime__generator_scheduler.rs bytes=281 sha256=554718fa3ace3f0acb4211d2e7e395f57db97d5695ab13869ee328735f5b1803
"//! Generator Scheduling via Bandit Optimization.\n//!\n//! It treats each generator as a bandit arm and biases proposal mass toward\n//! generators with high effective Φ₁ variance. Under the ranking assumptions\n//! used in the formal efficiency theor
<truncated 13455 bytes>
// --- end source: omega_engine_v0.1.0__obstruction_engine__runtime__generator_scheduler.rs
