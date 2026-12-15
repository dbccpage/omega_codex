//! dirichlet_registry.rs
//! Persistent registry for Dirichlet memory engines.

// contract:declared
pub const CONTRACT_ID: &'static str = "RUNTIME_DIRICHLET_PRIOR_REGISTRY";

use std::collections::HashMap;
use crate::types::dirichlet_state::{RegistryState, UpdateResult};
use crate::types::dirichlet_error::DirichletError;
use crate::learning::dirichlet_prior::DirichletPrior;

pub type ProblemClassKey = String;

#[derive(Clone, Debug, Default)]
pub struct DirichletRegistry {
    pub priors: HashMap<ProblemClassKey, DirichletPrior>,
}

impl DirichletRegistry {
    pub fn new() -> Self {
        DirichletRegistry { priors: HashMap::new() }
    }

    pub fn get_or_create(
        &mut self,
        key: ProblemClassKey,
        labels: Vec<String>,
        initial_count: f64,
    ) -> Result<&mut DirichletPrior, DirichletError> {
        if !self.priors.contains_key(&key) {
            let prior = DirichletPrior::uniform(labels, initial_count)?;
            self.priors.insert(key.clone(), prior);
        }
        Ok(self.priors.get_mut(&key).unwrap())
    }

    pub fn update(
        &mut self,
        key: &str,
        idx: usize,
        delta: f64,
        delta_max: f64,
    ) -> Result<UpdateResult, DirichletError> {
        if let Some(prior) = self.priors.get_mut(key) {
            prior.update_hebbian(idx, delta, delta_max)
        } else {
            Err(DirichletError::UnknownKey(key.to_string()))
        }
    }

    pub fn to_state(&self) -> RegistryState {
        let mut states = Vec::new();
        for (k, p) in &self.priors {
            states.push((k.clone(), p.to_state()));
        }
        RegistryState { priors: states }
    }

    pub fn from_state(state: RegistryState) -> Result<Self, DirichletError> {
        let mut priors = HashMap::new();
        for (key, p_state) in state.priors {
            let prior = DirichletPrior::from_state(p_state)?;
            priors.insert(key, prior);
        }
        Ok(DirichletRegistry { priors })
    }
}
