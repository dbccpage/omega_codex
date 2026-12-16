// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_topology_preservation.rs bytes=4837 sha256=e4be08fffa275c23580cdd04aae3f09e7970fa00d04004ffa0c6fd10c5cbdecb
use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

use crate::obstruction_engine::types::Obstruction;

pub struct TopologyPreservationValidator;

#[derive(Debug, Clone)]
pub struct OwnedTopologyTransition {
    pub before: Obstruction,
    pub after: Obstruction,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TopologyPreservationWitness {
    pub preserved: bool,
}

impl ValidationWitness for TopologyPreservationWitness {
    fn property(&self) -> &'static str {
        "obstruction_topology_preservation"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum TopologyPreservationViolation {
    TopologyMismatch,
}

impl ValidationViolation for TopologyPreservationViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::TopologyMismatch => "TOPOLOGY_MISMATCH",
        }
    }
}

impl Validator<OwnedTopologyTransition> for TopologyPreservationValidator {
    type Witness = TopologyPreservationWitness;
    type Violation = TopologyPreservationViolation;

    const VALIDATOR_ID: &'static str = "V_TOPOLOGY_PRESERVATION_001";
    const SUBJECT_TYPE: &'static str = "OwnedTopologyTransition";
    const PROPERTY: &'static str = "obstruction_topology_preservation";

    fn validate(
        subject: &OwnedTopologyTransition,
    ) -> ValidationArtifact<Self::Witness, Self::Violation> {
        if subject.before.topology() == subject.after.topology() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(
                    TopologyPreservationWitness { preserved: true },
                ),
            }
        } else {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Invalid,
                payload: ValidationWitnessOrViolationSet::Violations(vec![
                    TopologyPreservationViolation::TopologyMismatch,
                ]),
            }
        }
    }
}

crate::submit_validator!(TopologyPreservationValidator, OwnedTopologyTransition);

#[cfg(test)]
mod tests {
    use crate::obstruction_engine::contracts::validation::testkit::{
        assert_validator_returns_invalid,
        assert_validator_returns_valid,
    };
    use crate::obstruction_engine::contracts::validation::validator::Validator;

    use crate::obstruction_engine::types::{Obstruction, Topology};

    use super::{TopologyPreservationValidator, OwnedTopologyTransition};

    #[test]
    fn trait_check() {
        fn assert_is_validator<V, S>() where V: Validator<S> {}
        assert_is_validator::<TopologyPreservationValidator, OwnedTopologyTransition>();
    }

    #[test]
    fn preserves_same_topology() {
        let before = Obstruction::new(
            Topology::Independent { edge_count: 0 },
            vec![1.0],
        )
        .unwrap();

        let after = Obstruction::new(
            Topology::Independent { edge_count: 0 },
            vec![2.0],
        )
        .unwrap();

        let subject = OwnedTopologyTransition {
            before,
            after,
        };

        let artifact = TopologyPreservationValidator::validate(&subject);
        assert_eq!(artifact.decision, crate::obstruction_engine::contracts::validation::decision::ValidationDecision::Valid);
    }

    #[test]
    fn detects_topology_mismatch() {
        let before = Obstruction::new(
            Topology::Independent { edge_count: 0 },
            vec![1.0],
        )
        .unwrap();

        let after = Obstruction::new(
            Topology::Independent { edge_count: 2 },
            vec![1.0],
        )
        .unwrap();

        let subject = OwnedTopologyTransition {
            before,
            after,
        };

        let artifact = TopologyPreservationValidator::validate(&subject);
        assert_eq!(artifact.decision, crate::obstruction_engine::contracts::validation::decision::ValidationDecision::Invalid);
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_topology_preservation.rs
// --- begin source: omega_engine_v0.0.1__validation__types__validation_topology_preservation.rs bytes=4617 sha256=38c7347cdc7a8e31285920713f63a0afc01356b6401d556fee9eceb625cfbca4
use serde::{Deserialize, Serialize};

use crate::contracts::base_contracts::witness::ValidationWitness;
use crate::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::contracts::validation::decision::ValidationDecision;
use crate::contracts::validation::validator::Validator;
use crate::contracts::validation::violation::ValidationViolation;

use crate::types::Obstruction;

pub struct TopologyPreservationValidator;

#[derive(Debug, Clone)]
pub struct OwnedTopologyTransition {
    pub before: Obstruction,
    pub after: Obstruction,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TopologyPreservationWitness {
    pub preserved: bool,
}

impl ValidationWitness for TopologyPreservationWitness {
    fn property(&self) -> &'static str {
        "obstruction_topology_preservation"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum TopologyPreservationViolation {
    TopologyMismatch,
}

impl ValidationViolation for TopologyPreservationViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::TopologyMismatch => "TOPOLOGY_MISMATCH",
        }
    }
}

impl Validator<OwnedTopologyTransition> for TopologyPreservationValidator {
    type Witness = TopologyPreservationWitness;
    type Violation = TopologyPreservationViolation;

    const VALIDATOR_ID: &'static str = "V_TOPOLOGY_PRESERVATION_001";
    const SUBJECT_TYPE: &'static str = "OwnedTopologyTransition";
    const PROPERTY: &'static str = "obstruction_topology_preservation";

    fn validate(
        subject: &OwnedTopologyTransition,
    ) -> ValidationArtifact<Self::Witness, Self::Violation> {
        if subject.before.topology() == subject.after.topology() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(
                    TopologyPreservationWitness { preserved: true },
                ),
            }
        } else {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Invalid,
                payload: ValidationWitnessOrViolationSet::Violations(vec![
                    TopologyPreservationViolation::TopologyMismatch,
                ]),
            }
        }
    }
}

crate::submit_validator!(TopologyPreservationValidator, OwnedTopologyTransition);

#[cfg(test)]
mod tests {
    use crate::contracts::validation::testkit::{
        assert_validator_returns_invalid,
        assert_validator_returns_valid,
    };
    use crate::contracts::validation::validator::Validator;

    use crate::types::{Obstruction, Topology};

    use super::{TopologyPreservationValidator, OwnedTopologyTransition};

    #[test]
    fn trait_check() {
        fn assert_is_validator<V, S>() where V: Validator<S> {}
        assert_is_validator::<TopologyPreservationValidator, OwnedTopologyTransition>();
    }

    #[test]
    fn preserves_same_topology() {
        let before = Obstruction::new(
            Topology::Independent { edge_count: 0 },
            vec![1.0],
        )
        .unwrap();

        let after = Obstruction::new(
            Topology::Independent { edge_count: 0 },
            vec![2.0],
        )
        .unwrap();

        let subject = OwnedTopologyTransition {
            before,
            after,
        };

        let artifact = TopologyPreservationValidator::validate(&subject);
        assert_eq!(artifact.decision, crate::contracts::validation::decision::ValidationDecision::Valid);
    }

    #[test]
    fn detects_topology_mismatch() {
        let before = Obstruction::new(
            Topology::Independent { edge_count: 0 },
            vec![1.0],
        )
        .unwrap();

        let after = Obstruction::new(
            Topology::Independent { edge_count: 2 },
            vec![1.0],
        )
        .unwrap();

        let subject = OwnedTopologyTransition {
            before,
            after,
        };

        let artifact = TopologyPreservationValidator::validate(&subject);
        assert_eq!(artifact.decision, crate::contracts::validation::decision::ValidationDecision::Invalid);
    }
}
// --- end source: omega_engine_v0.0.1__validation__types__validation_topology_preservation.rs
