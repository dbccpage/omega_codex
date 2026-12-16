//! dirichlet_prior.rs
//! Dirichlet Parameter Learning Memory Engine Core

// contract:declared
pub const CONTRACT_ID: &'static str = "LEARNING_DIRICHLET_PRIOR_UPDATE";

use crate::types::dirichlet_error::DirichletError;
use crate::types::dirichlet_state::{DirichletState, UpdateResult};

/// A Dirichlet distribution over discrete transform types.
#[derive(Clone, Debug)]
pub struct DirichletPrior {
    pub alpha: Vec<f64>,
    pub labels: Vec<String>,
    pub base_learning_rate: f64,
    pub decay: f64,
    pub alpha_min: f64,
    pub n_updates: u64,
    pub n_updates_per_cat: Vec<u64>,
    pub reward_sum: Vec<f64>,
    pub reward_sumsq: Vec<f64>,
}

impl DirichletPrior {
    pub fn uniform(labels: Vec<String>, initial_count: f64) -> Result<Self, DirichletError> {
        if labels.is_empty() {
            return Err(DirichletError::EmptyCategories);
        }
        if initial_count <= 0.0 {
            return Err(DirichletError::InvalidAlpha(initial_count));
        }
        let n = labels.len();
        Ok(DirichletPrior {
            alpha: vec![initial_count; n],
            labels,
            base_learning_rate: 1.0,
            decay: 0.999,
            alpha_min: 0.1,
            n_updates: 0,
            n_updates_per_cat: vec![0; n],
            reward_sumsq: vec![0.0; n],
            reward_sum: vec![0.0; n],
        })
    }

    pub fn with_alpha(
        labels: Vec<String>,
        alpha: Vec<f64>,
        base_learning_rate: f64,
        decay: f64,
        alpha_min: f64,
    ) -> Result<Self, DirichletError> {
        if labels.len() != alpha.len() {
            return Err(DirichletError::DimensionMismatch {
                expected: labels.len(),
                got: alpha.len(),
            });
        }
        let n = labels.len();
        Ok(DirichletPrior {
            alpha,
            labels,
            base_learning_rate,
            decay,
            alpha_min,
            n_updates: 0,
            n_updates_per_cat: vec![0; n],
            reward_sumsq: vec![0.0; n],
            reward_sum: vec![0.0; n],
        })
    }

    pub fn n_categories(&self) -> usize {
        self.alpha.len()
    }

    pub fn total_concentration(&self) -> f64 {
        self.alpha.iter().sum()
    }

    pub fn expected_probs(&self) -> Vec<f64> {
        let total = self.total_concentration();
        self.alpha.iter().map(|&a| a / total).collect()
    }

    pub fn variance(&self) -> Vec<f64> {
        let total = self.total_concentration();
        let denom = total * total * (total + 1.0);
        self.alpha.iter().map(|&a| a * (total - a) / denom).collect()
    }

    pub fn confidence(&self) -> f64 {
        self.total_concentration() / self.n_categories() as f64
    }

    pub fn mode(&self) -> Option<Vec<f64>> {
        let n = self.n_categories() as f64;
        let total = self.total_concentration();
        if self.alpha.iter().any(|&a| a <= 1.0) || total <= n {
            return None;
        }
        let denom = total - n;
        Some(self.alpha.iter().map(|&a| (a - 1.0) / denom).collect())
    }

    fn apply_decay(&mut self) {
        for a in self.alpha.iter_mut() {
            *a = (*a * self.decay).max(self.alpha_min);
        }
    }

    fn learning_rate_for_cat(&self, idx: usize) -> f64 {
        let visits = self.n_updates_per_cat[idx] as f64;
        self.base_learning_rate / (1.0 + visits)
    }

    pub fn update_hebbian(
        &mut self,
        idx: usize,
        delta: f64,
        delta_max: f64,
    ) -> Result<UpdateResult, DirichletError> {
        if idx >= self.n_categories() {
            return Err(DirichletError::IndexOutOfBounds { idx, n: self.n_categories() });
        }
        self.apply_decay();

        let reward = delta.clamp(0.0, delta_max);
        let eta = self.learning_rate_for_cat(idx);
        let increment = eta * reward;
        let old_alpha = self.alpha[idx];
        self.alpha[idx] += increment;
        self.n_updates += 1;
        self.n_updates_per_cat[idx] += 1;
        self.reward_sum[idx] += reward;
        self.reward_sumsq[idx] += reward * reward;

        Ok(UpdateResult {
            category: self.labels[idx].clone(),
            old_alpha,
            new_alpha: self.alpha[idx],
            increment,
            reward,
            total_concentration: self.total_concentration(),
            n_updates: self.n_updates,
        })
    }

    pub fn update_batch(
        &mut self,
        observations: &[(usize, f64)],
        delta_max: f64,
    ) -> Result<Vec<UpdateResult>, DirichletError> {
        for &(idx, _) in observations {
            if idx >= self.n_categories() {
                return Err(DirichletError::IndexOutOfBounds { idx, n: self.n_categories() });
            }
        }
        self.apply_decay();

        let mut results = Vec::with_capacity(observations.len());
        for &(idx, delta) in observations {
            let reward = delta.clamp(0.0, delta_max);
            let eta = self.learning_rate_for_cat(idx);
            let increment = eta * reward;
            let old_alpha = self.alpha[idx];
            self.alpha[idx] += increment;
            self.n_updates += 1;
            self.n_updates_per_cat[idx] += 1;
            self.reward_sum[idx] += reward;
            self.reward_sumsq[idx] += reward * reward;

            results.push(UpdateResult {
                category: self.labels[idx].clone(),
                old_alpha,
                new_alpha: self.alpha[idx],
                increment,
                reward,
                total_concentration: self.total_concentration(),
                n_updates: self.n_updates,
            });
        }
        Ok(results)
    }

    pub fn update_anti_hebbian(
        &mut self,
        idx: usize,
        delta: f64,
        penalty_rate: f64,
    ) -> Result<UpdateResult, DirichletError> {
        if idx >= self.n_categories() {
            return Err(DirichletError::IndexOutOfBounds { idx, n: self.n_categories() });
        }
        self.apply_decay();

        let penalty = if delta < 0.0 {
            (delta.abs() * penalty_rate).min(self.alpha[idx] - self.alpha_min)
        } else {
            0.0
        };
        let old_alpha = self.alpha[idx];
        self.alpha[idx] = (self.alpha[idx] - penalty).max(self.alpha_min);
        self.n_updates += 1;
        self.n_updates_per_cat[idx] += 1;
        
        let effective_reward = -delta.min(0.0);
        self.reward_sum[idx] += effective_reward;
        self.reward_sumsq[idx] += effective_reward * effective_reward;

        Ok(UpdateResult {
            category: self.labels[idx].clone(),
            old_alpha,
            new_alpha: self.alpha[idx],
            increment: -penalty,
            reward: effective_reward,
            total_concentration: self.total_concentration(),
            n_updates: self.n_updates,
        })
    }

    pub fn to_state(&self) -> DirichletState {
        DirichletState {
            alpha: self.alpha.clone(),
            labels: self.labels.clone(),
            base_learning_rate: self.base_learning_rate,
            decay: self.decay,
            alpha_min: self.alpha_min,
            n_updates: self.n_updates,
            n_updates_per_cat: self.n_updates_per_cat.clone(),
            reward_sum: self.reward_sum.clone(),
            reward_sumsq: self.reward_sumsq.clone(),
        }
    }

    pub fn from_state(state: DirichletState) -> Result<Self, DirichletError> {
        // Enforce invariants on alpha and counts
        if state.alpha.iter().any(|&a| a < state.alpha_min || !a.is_finite()) {
            return Err(DirichletError::InvalidAlpha(-1.0));
        }
        if state.labels.len() != state.alpha.len() {
            return Err(DirichletError::DimensionMismatch {
                expected: state.labels.len(),
                got: state.alpha.len()
            });
        }
        Ok(DirichletPrior {
            alpha: state.alpha,
            labels: state.labels,
            base_learning_rate: state.base_learning_rate,
            decay: state.decay,
            alpha_min: state.alpha_min,
            n_updates: state.n_updates,
            n_updates_per_cat: state.n_updates_per_cat,
            reward_sum: state.reward_sum,
            reward_sumsq: state.reward_sumsq,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn labels() -> Vec<String> {
        vec!["A".into(), "B".into(), "C".into()]
    }

    #[test]
    fn test_adaptive_learning_rate() {
        let mut prior = DirichletPrior::uniform(labels(), 1.0).unwrap();
        let res1 = prior.update_hebbian(0, 1.0, 1.0).unwrap();
        assert!(res1.increment > 0.0);
        let lr1 = prior.learning_rate_for_cat(0);
        let res2 = prior.update_hebbian(0, 1.0, 1.0).unwrap();
        let lr2 = prior.learning_rate_for_cat(0);
        assert!(lr2 < lr1);
        assert!(res2.increment < res1.increment);
    }
    
    #[test]
    fn test_anti_hebbian_floor() {
        let mut prior = DirichletPrior::uniform(labels(), 1.0).unwrap();
        prior.alpha_min = 0.5;
        let res = prior.update_anti_hebbian(0, -10.0, 1.0).unwrap();
        assert!(prior.alpha[0] >= 0.5);
    }
}
