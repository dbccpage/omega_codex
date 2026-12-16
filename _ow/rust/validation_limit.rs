// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_limit.rs bytes=4471 sha256=b98044ccf1b8a3c3b9803832e21f27706aa1c6b88960b87fa85ea2bc6be80754
use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;
use crate::obstruction_engine::types::FinitePosetGraph;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StructuralEquivalenceWitness {
    pub matched_nodes: usize,
    pub matched_edges: usize,
}

impl ValidationWitness for StructuralEquivalenceWitness {
    fn property(&self) -> &'static str {
        "finite_poset_structural_equivalence"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum StructuralEquivalenceViolation {
    NodeSetMismatch,
    CoveringEdgeMismatch,
}

impl ValidationViolation for StructuralEquivalenceViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::NodeSetMismatch => "NODE_SET_MISMATCH",
            Self::CoveringEdgeMismatch => "COVERING_EDGE_MISMATCH",
        }
    }
}

pub struct FinitePosetStructuralEquivalenceValidator;

impl Validator<(FinitePosetGraph, FinitePosetGraph, FinitePosetGraph)>
    for FinitePosetStructuralEquivalenceValidator
{
    type Witness = StructuralEquivalenceWitness;
    type Violation = StructuralEquivalenceViolation;

    const VALIDATOR_ID: &'static str = "V_POSET_STRUCT_EQ_001";
    const SUBJECT_TYPE: &'static str = "(FinitePosetGraph, FinitePosetGraph, FinitePosetGraph)";
    const PROPERTY: &'static str = "finite_poset_structural_equivalence";

    fn validate(
        subject: &(FinitePosetGraph, FinitePosetGraph, FinitePosetGraph),
    ) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let (a, b, result) = subject;

        let mut a_nodes = a.nodes().to_vec();
        a_nodes.sort();
        let mut b_nodes = b.nodes().to_vec();
        b_nodes.sort();
        let mut result_nodes = result.nodes().to_vec();
        result_nodes.sort();

        let mut violations = Vec::new();

        if a_nodes != b_nodes || a_nodes != result_nodes {
            violations.push(StructuralEquivalenceViolation::NodeSetMismatch);
        }

        let mut a_edges = a.covering_edges().to_vec();
        a_edges.sort();
        let mut b_edges = b.covering_edges().to_vec();
        b_edges.sort();
        let mut result_edges = result.covering_edges().to_vec();
        result_edges.sort();

        if a_edges != b_edges || a_edges != result_edges {
            violations.push(StructuralEquivalenceViolation::CoveringEdgeMismatch);
        }

        if violations.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(StructuralEquivalenceWitness {
                    matched_nodes: a_nodes.len(),
                    matched_edges: a_edges.len(),
                }),
            }
        } else {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Invalid,
                payload: ValidationWitnessOrViolationSet::Violations(violations),
            }
        }
    }
}

crate::submit_validator!(
    FinitePosetStructuralEquivalenceValidator,
    (FinitePosetGraph, FinitePosetGraph, FinitePosetGraph)
);

#[cfg(test)]
mod tests {
    use crate::obstruction_engine::contracts::validation::validator::Validator;
    fn assert_is_validator<V, S>()
    where
        V: Validator<S>,
    {
    }

    #[test]
    fn structural_equivalence_validator_trait_check() {
        use super::FinitePosetStructuralEquivalenceValidator;
        use crate::obstruction_engine::types::FinitePosetGraph;
        assert_is_validator::<
            FinitePosetStructuralEquivalenceValidator,
            (FinitePosetGraph, FinitePosetGraph, FinitePosetGraph),
        >();
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_limit.rs
// --- begin source: omega_engine_v0.0.1__validation__types__validation_limit.rs bytes=4302 sha256=dcd9d8b2f3be474b6bea46a1a2c8f459c154d103b9c22bea44ff01cf6d549ccf
use serde::{Deserialize, Serialize};

use crate::contracts::base_contracts::witness::ValidationWitness;
use crate::contracts::validation::artifact::{ValidationArtifact, ValidationWitnessOrViolationSet};
use crate::contracts::validation::decision::ValidationDecision;
use crate::contracts::validation::validator::Validator;
use crate::contracts::validation::violation::ValidationViolation;
use crate::types::FinitePosetGraph;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StructuralEquivalenceWitness {
    pub matched_nodes: usize,
    pub matched_edges: usize,
}

impl ValidationWitness for StructuralEquivalenceWitness {
    fn property(&self) -> &'static str {
        "finite_poset_structural_equivalence"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum StructuralEquivalenceViolation {
    NodeSetMismatch,
    CoveringEdgeMismatch,
}

impl ValidationViolation for StructuralEquivalenceViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::NodeSetMismatch => "NODE_SET_MISMATCH",
            Self::CoveringEdgeMismatch => "COVERING_EDGE_MISMATCH",
        }
    }
}

pub struct FinitePosetStructuralEquivalenceValidator;

impl Validator<(FinitePosetGraph, FinitePosetGraph, FinitePosetGraph)>
    for FinitePosetStructuralEquivalenceValidator
{
    type Witness = StructuralEquivalenceWitness;
    type Violation = StructuralEquivalenceViolation;

    const VALIDATOR_ID: &'static str = "V_POSET_STRUCT_EQ_001";
    const SUBJECT_TYPE: &'static str = "(FinitePosetGraph, FinitePosetGraph, FinitePosetGraph)";
    const PROPERTY: &'static str = "finite_poset_structural_equivalence";

    fn validate(
        subject: &(FinitePosetGraph, FinitePosetGraph, FinitePosetGraph),
    ) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let (a, b, result) = subject;

        let mut a_nodes = a.nodes().to_vec();
        a_nodes.sort();
        let mut b_nodes = b.nodes().to_vec();
        b_nodes.sort();
        let mut result_nodes = result.nodes().to_vec();
        result_nodes.sort();

        let mut violations = Vec::new();

        if a_nodes != b_nodes || a_nodes != result_nodes {
            violations.push(StructuralEquivalenceViolation::NodeSetMismatch);
        }

        let mut a_edges = a.covering_edges().to_vec();
        a_edges.sort();
        let mut b_edges = b.covering_edges().to_vec();
        b_edges.sort();
        let mut result_edges = result.covering_edges().to_vec();
        result_edges.sort();

        if a_edges != b_edges || a_edges != result_edges {
            violations.push(StructuralEquivalenceViolation::CoveringEdgeMismatch);
        }

        if violations.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(StructuralEquivalenceWitness {
                    matched_nodes: a_nodes.len(),
                    matched_edges: a_edges.len(),
                }),
            }
        } else {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Invalid,
                payload: ValidationWitnessOrViolationSet::Violations(violations),
            }
        }
    }
}

crate::submit_validator!(
    FinitePosetStructuralEquivalenceValidator,
    (FinitePosetGraph, FinitePosetGraph, FinitePosetGraph)
);

#[cfg(test)]
mod tests {
    use crate::contracts::validation::validator::Validator;
    fn assert_is_validator<V, S>()
    where
        V: Validator<S>,
    {
    }

    #[test]
    fn structural_equivalence_validator_trait_check() {
        use super::FinitePosetStructuralEquivalenceValidator;
        use crate::types::FinitePosetGraph;
        assert_is_validator::<
            FinitePosetStructuralEquivalenceValidator,
            (FinitePosetGraph, FinitePosetGraph, FinitePosetGraph),
        >();
    }
}
// --- end source: omega_engine_v0.0.1__validation__types__validation_limit.rs
