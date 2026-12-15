//! Hard structural constraint filtering for search candidates.
//!
//! Constraints here are syntactic/admissibility constraints only. This module
//! must not encode fitness, rewards, Phi, Xi, or acceptance policy.

use crate::obstruction_engine::generators::CandidateGenerator;
use crate::obstruction_engine::searches::beam::OmegaRawCandidate;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StructuralConstraint {
    TauMatchesEdges,
    MaxNodes(usize),
    MaxEdges(usize),
    NoSelfLoops,
    StrictIndexOrder,
}

impl StructuralConstraint {
    pub fn is_satisfied(&self, state: &OmegaRawCandidate) -> bool {
        match self {
            StructuralConstraint::TauMatchesEdges => state.tau.len() == state.graph.num_edges(),
            StructuralConstraint::MaxNodes(max) => state.graph.num_nodes() <= *max,
            StructuralConstraint::MaxEdges(max) => state.graph.num_edges() <= *max,
            StructuralConstraint::NoSelfLoops => state.graph.edges().iter().all(|(u, v)| u != v),
            StructuralConstraint::StrictIndexOrder => {
                state.graph.edges().iter().all(|(u, v)| u < v)
            }
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct ConstraintSet {
    pub constraints: Vec<StructuralConstraint>,
}

impl ConstraintSet {
    pub fn new(constraints: Vec<StructuralConstraint>) -> Self {
        Self { constraints }
    }

    pub fn is_satisfied(&self, state: &OmegaRawCandidate) -> bool {
        self.constraints
            .iter()
            .all(|constraint| constraint.is_satisfied(state))
    }
}

#[derive(Clone, Debug)]
pub struct ConstraintFilteredGenerator<G> {
    pub inner: G,
    pub constraints: ConstraintSet,
}

impl<G> ConstraintFilteredGenerator<G> {
    pub fn new(inner: G, constraints: ConstraintSet) -> Self {
        Self { inner, constraints }
    }
}

impl<G> CandidateGenerator<OmegaRawCandidate, OmegaRawCandidate> for ConstraintFilteredGenerator<G>
where
    G: CandidateGenerator<OmegaRawCandidate, OmegaRawCandidate>,
{
    fn generate(&self, state: &OmegaRawCandidate) -> Vec<OmegaRawCandidate> {
        self.inner
            .generate(state)
            .into_iter()
            .filter(|candidate| self.constraints.is_satisfied(candidate))
            .collect()
    }
}
