//! dirichlet_arm_proposal.rs
//! Arm selection proposals for Dirichlet parameter priors.

// contract:declared
pub const CONTRACT_ID: &'static str = "GENERATOR_DIRICHLET_ARM_PROPOSAL";

use crate::learning::dirichlet_prior::DirichletPrior;
use crate::generators::deterministic_sampling::gamma_sample;

pub struct DirichletArmProposal;

impl DirichletArmProposal {
    pub fn thompson_sample(prior: &DirichletPrior, seed: u64) -> usize {
        let mut rng = seed;
        let mut samples = vec![0.0; prior.n_categories()];
        for (i, &alpha_i) in prior.alpha.iter().enumerate() {
            samples[i] = gamma_sample(alpha_i, &mut rng);
        }
        let total: f64 = samples.iter().sum();
        if total <= 1e-15 {
            return 0;
        }
        samples.iter().enumerate()
            .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal))
            .map(|(i, _)| i)
            .unwrap_or(0)
    }

    pub fn ucb_value(prior: &DirichletPrior, idx: usize, total_steps: u64) -> f64 {
        let n_i = prior.n_updates_per_cat[idx];
        if n_i == 0 {
            return f64::INFINITY;
        }
        let mean = prior.reward_sum[idx] / (n_i as f64);
        let bonus = (2.0 * (total_steps as f64).ln() / (n_i as f64)).sqrt();
        mean + bonus
    }

    pub fn ucb_select(prior: &DirichletPrior, total_steps: u64) -> usize {
        (0..prior.n_categories())
            .max_by(|&i, &j| {
                let v_i = Self::ucb_value(prior, i, total_steps);
                let v_j = Self::ucb_value(prior, j, total_steps);
                v_i.partial_cmp(&v_j).unwrap_or(std::cmp::Ordering::Equal)
            })
            .unwrap()
    }
}
