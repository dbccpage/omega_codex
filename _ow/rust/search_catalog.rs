//! Search strategy catalog.
//!
//! The catalog enumerates generator families and dispatches raw candidate
//! generation. It does not evaluate, score, rank, accept, or reject candidates.

use crate::obstruction_engine::generators::CandidateGenerator;
use crate::obstruction_engine::searches::beam::{OmegaRawCandidate, StructuralCandidateGenerator};
use crate::obstruction_engine::searches::constraint_satisfaction::{
    ConstraintFilteredGenerator, ConstraintSet, StructuralConstraint,
};
use crate::obstruction_engine::searches::grammar::{GrammarGuidedGenerator, GrammarProduction};
use crate::obstruction_engine::searches::metamorphic::MetamorphicGenerator;

#[derive(Clone, Debug)]
pub enum SearchStrategy {
    Structural,
    GrammarGuided {
        productions: Vec<GrammarProduction>,
    },
    Metamorphic,
    ConstraintFilteredStructural {
        constraints: Vec<StructuralConstraint>,
    },
}

impl SearchStrategy {
    pub fn generate(&self, state: &OmegaRawCandidate) -> Vec<OmegaRawCandidate> {
        match self {
            SearchStrategy::Structural => StructuralCandidateGenerator::default().generate(state),
            SearchStrategy::GrammarGuided { productions } => GrammarGuidedGenerator {
                productions: productions.clone(),
            }
            .generate(state),
            SearchStrategy::Metamorphic => MetamorphicGenerator::default().generate(state),
            SearchStrategy::ConstraintFilteredStructural { constraints } => {
                ConstraintFilteredGenerator::new(
                    StructuralCandidateGenerator::default(),
                    ConstraintSet::new(constraints.clone()),
                )
                .generate(state)
            }
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct SearchCatalog {
    pub strategies: Vec<SearchStrategy>,
}

impl SearchCatalog {
    pub fn structural_default() -> Self {
        Self {
            strategies: vec![
                SearchStrategy::Structural,
                SearchStrategy::GrammarGuided {
                    productions: GrammarGuidedGenerator::structural_default().productions,
                },
                SearchStrategy::Metamorphic,
            ],
        }
    }

    pub fn generate_all(&self, state: &OmegaRawCandidate) -> Vec<OmegaRawCandidate> {
        self.strategies
            .iter()
            .flat_map(|strategy| strategy.generate(state))
            .collect()
    }
}
