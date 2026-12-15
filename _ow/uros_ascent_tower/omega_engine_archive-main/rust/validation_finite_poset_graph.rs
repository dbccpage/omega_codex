// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_finite_poset_graph.rs bytes=2874 sha256=3ac9c806874e20ef027417d95b0590879aec041028dceaf181bfceeb20c7dce0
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_finite_poset_graph.rs
// --- begin source: omega_engine_v0.0.1__validation__types__validation_finite_poset_graph.rs bytes=2774 sha256=c896c69f6db6ec16335e5705e7ea000c5a3daafd9f381764e57e3c67b0a50d46
use std::collections::HashSet;
use serde::{Deserialize, Serialize};

use crate::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::contracts::validation::decision::ValidationDecision;
use crate::contracts::validation::validator::Validator;
use crate::types::finite_poset_graph::FinitePosetGraph;

use crate::contracts::types::contract_finite_poset_graph::{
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
// --- end source: omega_engine_v0.0.1__validation__types__validation_finite_poset_graph.rs
