//! dirichlet_state.rs
//! Base state types for Dirichlet parameter memory.

// contract:declared
pub const CONTRACT_ID: &'static str = "BASETYPE_DIRICHLET_STATE";

use serde::{Serialize, Deserialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct UpdateResult {
    pub category: String,
    pub old_alpha: f64,
    pub new_alpha: f64,
    pub increment: f64,
    pub reward: f64,
    pub total_concentration: f64,
    pub n_updates: u64,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DirichletState {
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

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RegistryState {
    pub priors: Vec<(String, DirichletState)>,
}
