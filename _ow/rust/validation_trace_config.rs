// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_trace_config.rs bytes=2030 sha256=0dd5e6f1bba864bd7eaa887017bf93924d3e95e0fe8a211a982944d8a0409bde
use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;

use crate::obstruction_engine::contracts::types::contract_trace_config::{
    TraceConfigViolation, TraceConfigWitness,
};
use crate::obstruction_engine::types::trace_config::TraceConfig;

pub struct TraceConfigValidator;
impl Validator<TraceConfig> for TraceConfigValidator {
    type Witness = TraceConfigWitness;
    type Violation = TraceConfigViolation;
    const VALIDATOR_ID: &'static str = "V_TRACE_CONFIG_001";
    const SUBJECT_TYPE: &'static str = "TraceConfig";
    const PROPERTY: &'static str = "trace_config_validity";

    fn validate(config: &TraceConfig) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut v = Vec::new();
        if config.target_base_dir().as_os_str().is_empty() {
            v.push(TraceConfigViolation::EmptyBaseDir);
        }
        if !config.trace_enabled() && !config.narrative_enabled() {
            v.push(TraceConfigViolation::NoOutputsEnabled);
        }

        if v.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(TraceConfigWitness),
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
crate::submit_validator!(TraceConfigValidator, TraceConfig);
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_trace_config.rs
// --- begin source: omega_engine_v0.0.1__validation__types__validation_trace_config.rs bytes=1912 sha256=ba7de14517cb703589192206c915c53b463ce74e9773553b9d79e8b9c7c2740f
use crate::contracts::validation::artifact::{ValidationArtifact, ValidationWitnessOrViolationSet};
use crate::contracts::validation::decision::ValidationDecision;
use crate::contracts::validation::validator::Validator;

use crate::contracts::types::contract_trace_config::{TraceConfigViolation, TraceConfigWitness};
use crate::types::trace_config::TraceConfig;

pub struct TraceConfigValidator;
impl Validator<TraceConfig> for TraceConfigValidator {
    type Witness = TraceConfigWitness;
    type Violation = TraceConfigViolation;
    const VALIDATOR_ID: &'static str = "V_TRACE_CONFIG_001";
    const SUBJECT_TYPE: &'static str = "TraceConfig";
    const PROPERTY: &'static str = "trace_config_validity";

    fn validate(config: &TraceConfig) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut v = Vec::new();
        if config.target_base_dir().as_os_str().is_empty() {
            v.push(TraceConfigViolation::EmptyBaseDir);
        }
        if !config.trace_enabled() && !config.narrative_enabled() {
            v.push(TraceConfigViolation::NoOutputsEnabled);
        }

        if v.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(TraceConfigWitness),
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
crate::submit_validator!(TraceConfigValidator, TraceConfig);
// --- end source: omega_engine_v0.0.1__validation__types__validation_trace_config.rs
