//! Grammar-guided structural candidate generation.
//!
//! This module constrains candidate generation by syntactic productions only.
//! It does not score, rank, evaluate, or accept candidates.

use crate::obstruction_engine::generators::CandidateGenerator;
use crate::obstruction_engine::searches::beam::{apply_omega_action, OmegaAction, OmegaRawCandidate};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GrammarPredicate {
    TauMatchesEdges,
    MinNodes(usize),
    MaxNodes(usize),
    MinEdges(usize),
    MaxEdges(usize),
}

impl GrammarPredicate {
    pub fn holds(&self, state: &OmegaRawCandidate) -> bool {
        match self {
            GrammarPredicate::TauMatchesEdges => state.tau.len() == state.graph.num_edges(),
            GrammarPredicate::MinNodes(n) => state.graph.num_nodes() >= *n,
            GrammarPredicate::MaxNodes(n) => state.graph.num_nodes() <= *n,
            GrammarPredicate::MinEdges(n) => state.graph.num_edges() >= *n,
            GrammarPredicate::MaxEdges(n) => state.graph.num_edges() <= *n,
        }
    }
}

#[derive(Clone, Debug)]
pub struct GrammarProduction {
    pub name: String,
    pub preconditions: Vec<GrammarPredicate>,
    pub action: OmegaAction,
}

impl GrammarProduction {
    pub fn new(name: impl Into<String>, action: OmegaAction) -> Self {
        Self {
            name: name.into(),
            preconditions: vec![GrammarPredicate::TauMatchesEdges],
            action,
        }
    }

    pub fn with_preconditions(
        name: impl Into<String>,
        action: OmegaAction,
        preconditions: Vec<GrammarPredicate>,
    ) -> Self {
        Self {
            name: name.into(),
            preconditions,
            action,
        }
    }

    pub fn is_applicable(&self, state: &OmegaRawCandidate) -> bool {
        self.preconditions
            .iter()
            .all(|predicate| predicate.holds(state))
    }
}

#[derive(Clone, Debug)]
pub struct GrammarGuidedGenerator {
    pub productions: Vec<GrammarProduction>,
}

impl GrammarGuidedGenerator {
    pub fn structural_default() -> Self {
        Self {
            productions: vec![
                GrammarProduction::new("bridge", OmegaAction::Bridge),
                GrammarProduction::new("split", OmegaAction::Split),
                GrammarProduction::new("sequence", OmegaAction::Sequence),
                GrammarProduction::new("decompose", OmegaAction::Decompose),
                GrammarProduction::new("reconcile", OmegaAction::Reconcile),
            ],
        }
    }
}

impl CandidateGenerator<OmegaRawCandidate, OmegaRawCandidate> for GrammarGuidedGenerator {
    fn generate(&self, state: &OmegaRawCandidate) -> Vec<OmegaRawCandidate> {
        self.productions
            .iter()
            .filter(|production| production.is_applicable(state))
            .filter_map(|production| apply_omega_action(state, &production.action).ok())
            .collect()
    }
}
