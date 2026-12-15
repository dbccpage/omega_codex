// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_trace_paths.rs bytes=2086 sha256=5673b4f29d61b20ce1bee40c0224290d3f65af0cb5c6de5e6638a3e2059c6c97
use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;

use crate::obstruction_engine::contracts::types::contract_trace_paths::{
    TracePathsViolation, TracePathsWitness,
};
use crate::obstruction_engine::types::trace_paths::TraceArtifactPair;

pub struct TracePathsValidator;
impl Validator<TraceArtifactPair> for TracePathsValidator {
    type Witness = TracePathsWitness;
    type Violation = TracePathsViolation;
    const VALIDATOR_ID: &'static str = "V_TRACE_PATHS_001";
    const SUBJECT_TYPE: &'static str = "TraceArtifactPair";
    const PROPERTY: &'static str = "trace_paths_validity";

    fn validate(paths: &TraceArtifactPair) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut v = Vec::new();
        if paths.trace_path().extension().and_then(|s| s.to_str()) != Some("json") {
            v.push(TracePathsViolation::TraceNotJson);
        }
        if paths.narrative_path().extension().and_then(|s| s.to_str()) != Some("md") {
            v.push(TracePathsViolation::NarrativeNotMd);
        }

        if v.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(TracePathsWitness),
            }
        } else {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Invalid,
                payload: ValidationWitnessOrViolationSet::Violations(v),
            }
        }
    }
}
crate::submit_validator!(TracePathsValidator, TraceArtifactPair);
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_trace_paths.rs
// --- begin source: omega_engine_v0.0.1__validation__types__validation_trace_paths.rs bytes=1968 sha256=c4b5f24cd708a30e3e0bdab1c1daf5d08a73a4d9be179bf334851b4e923c302d
use crate::contracts::validation::artifact::{ValidationArtifact, ValidationWitnessOrViolationSet};
use crate::contracts::validation::decision::ValidationDecision;
use crate::contracts::validation::validator::Validator;

use crate::contracts::types::contract_trace_paths::{TracePathsViolation, TracePathsWitness};
use crate::types::trace_paths::TraceArtifactPair;

pub struct TracePathsValidator;
impl Validator<TraceArtifactPair> for TracePathsValidator {
    type Witness = TracePathsWitness;
    type Violation = TracePathsViolation;
    const VALIDATOR_ID: &'static str = "V_TRACE_PATHS_001";
    const SUBJECT_TYPE: &'static str = "TraceArtifactPair";
    const PROPERTY: &'static str = "trace_paths_validity";

    fn validate(paths: &TraceArtifactPair) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut v = Vec::new();
        if paths.trace_path().extension().and_then(|s| s.to_str()) != Some("json") {
            v.push(TracePathsViolation::TraceNotJson);
        }
        if paths.narrative_path().extension().and_then(|s| s.to_str()) != Some("md") {
            v.push(TracePathsViolation::NarrativeNotMd);
        }

        if v.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(TracePathsWitness),
            }
        } else {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Invalid,
                payload: ValidationWitnessOrViolationSet::Violations(v),
            }
        }
    }
}
crate::submit_validator!(TracePathsValidator, TraceArtifactPair);
// --- end source: omega_engine_v0.0.1__validation__types__validation_trace_paths.rs
