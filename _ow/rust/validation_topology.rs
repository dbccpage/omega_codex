// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_topology.rs bytes=6000 sha256=fe0a8ba493de7ad2b306a1b0c09ca5f404cee2c4b7ca2db88bdbc67a5b5c81b1
use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

use crate::obstruction_engine::types::{FinitePosetGraph, FinitePosetGraphError, Topology};

use crate::obstruction_engine::contracts::types::contract_topology::{
    TopologyValidationWitness, TopologyValidationViolation,
};

pub struct TopologyValidator;

impl Validator<Topology> for TopologyValidator {
    type Witness = TopologyValidationWitness;
    type Violation = TopologyValidationViolation;

    const VALIDATOR_ID: &'static str = "V_TOPOLOGY_001";
    const SUBJECT_TYPE: &'static str = "Topology";
    const PROPERTY: &'static str = "topology_structural_admissibility";

    fn validate(subject: &Topology) -> ValidationArtifact<Self::Witness, Self::Violation> {
        match subject {
            Topology::Independent { edge_count } => {
                // Strict null-topology rule (aligns with comment)
                if *edge_count == 0 {
                    ValidationArtifact {
                        validator_id: Self::VALIDATOR_ID,
                        subject_type: Self::SUBJECT_TYPE,
                        property: Self::PROPERTY,
                        decision: ValidationDecision::Valid,
                        payload: ValidationWitnessOrViolationSet::Witness(
                            TopologyValidationWitness::Independent {
                                edge_count: *edge_count,
                            },
                        ),
                    }
                } else {
                    ValidationArtifact {
                        validator_id: Self::VALIDATOR_ID,
                        subject_type: Self::SUBJECT_TYPE,
                        property: Self::PROPERTY,
                        decision: ValidationDecision::Invalid,
                        payload: ValidationWitnessOrViolationSet::Violations(vec![
                            TopologyValidationViolation::InvalidIndependentEdgeCount {
                                edge_count: *edge_count,
                            },
                        ]),
                    }
                }
            }

            Topology::Graph(graph) => match validate_finite_poset_graph(graph) {
                Ok(()) => ValidationArtifact {
                    validator_id: Self::VALIDATOR_ID,
                    subject_type: Self::SUBJECT_TYPE,
                    property: Self::PROPERTY,
                    decision: ValidationDecision::Valid,
                    payload: ValidationWitnessOrViolationSet::Witness(
                        TopologyValidationWitness::Graph {
                            num_nodes: graph.num_nodes(),
                            num_edges: graph.num_edges(),
                        },
                    ),
                },
                Err(v) => ValidationArtifact {
                    validator_id: Self::VALIDATOR_ID,
                    subject_type: Self::SUBJECT_TYPE,
                    property: Self::PROPERTY,
                    decision: ValidationDecision::Invalid,
                    payload: ValidationWitnessOrViolationSet::Violations(vec![v]),
                },
            },
        }
    }
}

fn validate_finite_poset_graph(
    graph: &FinitePosetGraph,
) -> Result<(), TopologyValidationViolation> {
    // Replace with real validator when available
    // Strict structural pass-through stub
    let _ = graph;
    Ok(())
}

#[allow(dead_code)]
pub fn map_finite_poset_graph_error(err: FinitePosetGraphError) -> TopologyValidationViolation {
    match err {
        FinitePosetGraphError::NodeCountMismatch => TopologyValidationViolation::GraphNodeCountMismatch,
        FinitePosetGraphError::InvalidNodeIndex => TopologyValidationViolation::GraphInvalidNodeIndex,
        FinitePosetGraphError::IndexOutOfRange(_) => TopologyValidationViolation::GraphIndexOutOfRange,
        FinitePosetGraphError::SelfLoop(_) => TopologyValidationViolation::GraphSelfLoop,
        FinitePosetGraphError::DuplicateEdge(_, _) => TopologyValidationViolation::GraphDuplicateEdge,
    }
}

crate::submit_validator!(TopologyValidator, Topology);

#[cfg(test)]
mod tests {
    use crate::obstruction_engine::contracts::validation::validator::Validator;
    use crate::obstruction_engine::types::{FinitePosetGraph, Topology};
    use super::TopologyValidator;

    fn assert_is_validator<V, S>()
    where
        V: Validator<S>,
    {}

    #[test]
    fn valid_independent_zero() {
        assert_is_validator::<TopologyValidator, Topology>();
        
        let topology = Topology::Independent { edge_count: 0 };
        let artifact = TopologyValidator::validate(&topology);
        
        assert_eq!(artifact.decision, crate::obstruction_engine::contracts::validation::decision::ValidationDecision::Valid);
    }

    #[test]
    fn invalid_independent_nonzero() {
        let topology = Topology::Independent { edge_count: 3 };
        let artifact = TopologyValidator::validate(&topology);

        assert_eq!(artifact.decision, crate::obstruction_engine::contracts::validation::decision::ValidationDecision::Invalid);
    }

    #[test]
    fn valid_graph_stub() {
        let graph = FinitePosetGraph::new(0, vec![]);
        let topology = Topology::Graph(graph);

        let artifact = TopologyValidator::validate(&topology);
        assert_eq!(artifact.decision, crate::obstruction_engine::contracts::validation::decision::ValidationDecision::Valid);
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_topology.rs
// --- begin source: omega_engine_v0.0.1__validation__types__validation_topology.rs bytes=5760 sha256=de8de8c8672c3a3fb5575b2c057eb029c3e69402acf17edea43646d63c94fe29
use serde::{Deserialize, Serialize};

use crate::contracts::base_contracts::witness::ValidationWitness;
use crate::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::contracts::validation::decision::ValidationDecision;
use crate::contracts::validation::validator::Validator;
use crate::contracts::validation::violation::ValidationViolation;

use crate::types::{FinitePosetGraph, FinitePosetGraphError, Topology};

use crate::contracts::types::contract_topology::{
    TopologyValidationWitness, TopologyValidationViolation,
};

pub struct TopologyValidator;

impl Validator<Topology> for TopologyValidator {
    type Witness = TopologyValidationWitness;
    type Violation = TopologyValidationViolation;

    const VALIDATOR_ID: &'static str = "V_TOPOLOGY_001";
    const SUBJECT_TYPE: &'static str = "Topology";
    const PROPERTY: &'static str = "topology_structural_admissibility";

    fn validate(subject: &Topology) -> ValidationArtifact<Self::Witness, Self::Violation> {
        match subject {
            Topology::Independent { edge_count } => {
                // Strict null-topology rule (aligns with comment)
                if *edge_count == 0 {
                    ValidationArtifact {
                        validator_id: Self::VALIDATOR_ID,
                        subject_type: Self::SUBJECT_TYPE,
                        property: Self::PROPERTY,
                        decision: ValidationDecision::Valid,
                        payload: ValidationWitnessOrViolationSet::Witness(
                            TopologyValidationWitness::Independent {
                                edge_count: *edge_count,
                            },
                        ),
                    }
                } else {
                    ValidationArtifact {
                        validator_id: Self::VALIDATOR_ID,
                        subject_type: Self::SUBJECT_TYPE,
                        property: Self::PROPERTY,
                        decision: ValidationDecision::Invalid,
                        payload: ValidationWitnessOrViolationSet::Violations(vec![
                            TopologyValidationViolation::InvalidIndependentEdgeCount {
                                edge_count: *edge_count,
                            },
                        ]),
                    }
                }
            }

            Topology::Graph(graph) => match validate_finite_poset_graph(graph) {
                Ok(()) => ValidationArtifact {
                    validator_id: Self::VALIDATOR_ID,
                    subject_type: Self::SUBJECT_TYPE,
                    property: Self::PROPERTY,
                    decision: ValidationDecision::Valid,
                    payload: ValidationWitnessOrViolationSet::Witness(
                        TopologyValidationWitness::Graph {
                            num_nodes: graph.num_nodes(),
                            num_edges: graph.num_edges(),
                        },
                    ),
                },
                Err(v) => ValidationArtifact {
                    validator_id: Self::VALIDATOR_ID,
                    subject_type: Self::SUBJECT_TYPE,
                    property: Self::PROPERTY,
                    decision: ValidationDecision::Invalid,
                    payload: ValidationWitnessOrViolationSet::Violations(vec![v]),
                },
            },
        }
    }
}

fn validate_finite_poset_graph(
    graph: &FinitePosetGraph,
) -> Result<(), TopologyValidationViolation> {
    // Replace with real validator when available
    // Strict structural pass-through stub
    let _ = graph;
    Ok(())
}

#[allow(dead_code)]
pub fn map_finite_poset_graph_error(err: FinitePosetGraphError) -> TopologyValidationViolation {
    match err {
        FinitePosetGraphError::NodeCountMismatch => TopologyValidationViolation::GraphNodeCountMismatch,
        FinitePosetGraphError::InvalidNodeIndex => TopologyValidationViolation::GraphInvalidNodeIndex,
        FinitePosetGraphError::IndexOutOfRange(_) => TopologyValidationViolation::GraphIndexOutOfRange,
        FinitePosetGraphError::SelfLoop(_) => TopologyValidationViolation::GraphSelfLoop,
        FinitePosetGraphError::DuplicateEdge(_, _) => TopologyValidationViolation::GraphDuplicateEdge,
    }
}

crate::submit_validator!(TopologyValidator, Topology);

#[cfg(test)]
mod tests {
    use crate::contracts::validation::validator::Validator;
    use crate::types::{FinitePosetGraph, Topology};
    use super::TopologyValidator;

    fn assert_is_validator<V, S>()
    where
        V: Validator<S>,
    {}

    #[test]
    fn valid_independent_zero() {
        assert_is_validator::<TopologyValidator, Topology>();
        
        let topology = Topology::Independent { edge_count: 0 };
        let artifact = TopologyValidator::validate(&topology);
        
        assert_eq!(artifact.decision, crate::contracts::validation::decision::ValidationDecision::Valid);
    }

    #[test]
    fn invalid_independent_nonzero() {
        let topology = Topology::Independent { edge_count: 3 };
        let artifact = TopologyValidator::validate(&topology);

        assert_eq!(artifact.decision, crate::contracts::validation::decision::ValidationDecision::Invalid);
    }

    #[test]
    fn valid_graph_stub() {
        let graph = FinitePosetGraph::new(0, vec![]);
        let topology = Topology::Graph(graph);

        let artifact = TopologyValidator::validate(&topology);
        assert_eq!(artifact.decision, crate::contracts::validation::decision::ValidationDecision::Valid);
    }
}
// --- end source: omega_engine_v0.0.1__validation__types__validation_topology.rs
