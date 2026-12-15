use std::collections::HashSet;
use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;

use crate::obstruction_engine::contracts::types::contract_finite_poset_graph::{
    FinitePosetGraphValidityWitness, FinitePosetGraphValidityViolation,
};

pub struct FinitePosetGraphValidator;

impl Validator<FinitePosetGraph> for FinitePosetGraphValidator {
    type Witness = FinitePosetGraphValidityWitness;
    type Violation = FinitePosetGraphValidityViolation;

    const VALIDATOR_ID: &'static str = "V_FINITE_POSET_GRAPH_001";
    const SUBJECT_TYPE: &'static str = "FinitePosetGraph";
    const PROPERTY: &'static str = "finite_poset_graph_validity";

    fn validate(graph: &FinitePosetGraph) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut violations = Vec::new();
        let mut edges_seen = HashSet::new();

        for &(u, v) in graph.edges() {
            if u >= graph.num_nodes() {
                violations.push(FinitePosetGraphValidityViolation::IndexOutOfRange { node: u, limit: graph.num_nodes() });
            }
            if v >= graph.num_nodes() {
                violations.push(FinitePosetGraphValidityViolation::IndexOutOfRange { node: v, limit: graph.num_nodes() });
            }
            if u == v {
                violations.push(FinitePosetGraphValidityViolation::SelfLoop { node: u });
            }
            if !edges_seen.insert((u, v)) {
                violations.push(FinitePosetGraphValidityViolation::DuplicateEdge { source: u, target: v });
            }
        }

        if violations.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(FinitePosetGraphValidityWitness {
                    num_nodes: graph.num_nodes(),
                    num_edges: graph.num_edges(),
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

crate::submit_validator!(FinitePosetGraphValidator, FinitePosetGraph);
