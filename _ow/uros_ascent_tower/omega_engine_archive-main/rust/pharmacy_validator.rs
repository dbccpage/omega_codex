use crate::obstruction_engine::runtime::pharmacy_catalog::{
    AdmissionBasis, AntiMorphismClass, Catalog, EvidenceStrength, FailureObservation, MotifCluster,
    OperatorRegistryEntry, OperatorType, Operatorizability, PharmacyStatus, RecordType,
    RuntimeAction,
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ValidationError {
    WrongRecordType {
        expected: RecordType,
        found: RecordType,
        id: String,
    },

    EmptyField {
        field: &'static str,
        id: String,
    },

    InvalidRange {
        field: &'static str,
        id: String,
        message: String,
    },

    InvalidReference {
        field: &'static str,
        id: String,
        reference: String,
    },

    DuplicateId {
        kind: &'static str,
        id: String,
    },

    InvalidState {
        id: String,
        message: String,
    },

    CrossDomainMismatch {
        id: String,
        message: String,
    },
}

pub type ValidationResult<T> = Result<T, Vec<ValidationError>>;

pub fn validate_catalog(catalog: &Catalog) -> ValidationResult<()> {
    let mut errors = Vec::new();

    let mut seen_obs = BTreeSet::new();
    let mut seen_motifs = BTreeSet::new();
    let mut seen_anti = BTreeSet::new();
    let mut seen_ops = BTreeSet::new();

    for obs in &catalog.observations {
        if !seen_obs.insert(obs.observation_id.clone()) {
            errors.push(ValidationError::DuplicateId {
                kind: "failure_observation",
                id: obs.observation_id.clone(),
            });
        }
        validate_failure_observation(obs, &mut errors);
    }

    for motif in &catalog.motif_clusters {
        if !seen_motifs.insert(motif.motif_id.clone()) {
            errors.push(ValidationError::DuplicateId {
                kind: "motif_cluster",
                id: motif.motif_id.clone(),
            });
        }
        validate_motif_cluster(motif, &mut errors);
    }

    for anti in &catalog.anti_morphisms {
        if !seen_anti.insert(anti.anti_morphism_id.clone()) {
            errors.push(ValidationError::DuplicateId {
                kind: "anti_morphism_class",
                id: anti.anti_morphism_id.clone(),
            });
        }
        validate_anti_morphism(anti, &mut errors);
    }

    for op in &catalog.operator_registry {
        if !seen_ops.insert(op.operator_id.clone()) {
            errors.push(ValidationError::DuplicateId {
                kind: "operator_registry_entry",
                id: op.operator_id.clone(),
            });
        }
        validate_operator_registry_entry(op, &mut errors);
    }

    validate_cross_references(catalog, &mut errors);

    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

pub fn validate_failure_observation(obs: &FailureObservation, errors: &mut Vec<ValidationError>) {
    if obs.record_type != RecordType::FailureObservation {
        errors.push(ValidationError::WrongRecordType {
            expected: RecordType::FailureObservation,
            found: obs.record_type.clone(),
            id: obs.observation_id.clone(),
        });
    }

    require_non_empty(
        &obs.observation_id,
        "observation_id",
        &obs.observation_id,
        errors,
    );
    require_non_empty(&obs.subdomain, "subdomain", &obs.observation_id, errors);
    require_non_empty(
        &obs.failure_class,
        "failure_class",
        &obs.observation_id,
        errors,
    );
    require_non_empty(
        &obs.failure_code,
        "failure_code",
        &obs.observation_id,
        errors,
    );

    if obs.severity > 5 {
        errors.push(ValidationError::InvalidRange {
            field: "severity",
            id: obs.observation_id.clone(),
            message: "severity must be in 0..=5".to_string(),
        });
    }

    if !(0.0..=1.0).contains(&obs.confidence) {
        errors.push(ValidationError::InvalidRange {
            field: "confidence",
            id: obs.observation_id.clone(),
            message: "confidence must be in 0.0..=1.0".to_string(),
        });
    }

    if let Some(total_failures) = obs.total_failures {
        if total_failures == 0 && !obs.failure_modes.is_empty() {
            errors.push(ValidationError::InvalidState {
                id: obs.observation_id.clone(),
                message: "total_failures=0 but failure_modes is non-empty".to_string(),
            });
        }
    }
}

pub fn validate_motif_cluster(motif: &MotifCluster, errors: &mut Vec<ValidationError>) {
    if motif.record_type != RecordType::MotifCluster {
        errors.push(ValidationError::WrongRecordType {
            expected: RecordType::MotifCluster,
            found: motif.record_type.clone(),
            id: motif.motif_id.clone(),
        });
    }

    require_non_empty(&motif.motif_id, "motif_id", &motif.motif_id, errors);
    require_non_empty(&motif.subdomain, "subdomain", &motif.motif_id, errors);
    require_non_empty(
        &motif.failure_class,
        "failure_class",
        &motif.motif_id,
        errors,
    );
    require_non_empty(&motif.failure_code, "failure_code", &motif.motif_id, errors);
    require_non_empty(&motif.display_name, "display_name", &motif.motif_id, errors);
    require_non_empty(
        &motif.topology_signature,
        "topology_signature",
        &motif.motif_id,
        errors,
    );
    require_non_empty(
        &motif.graph_topology,
        "graph_topology",
        &motif.motif_id,
        errors,
    );

    if motif.times_seen < motif.distinct_runs {
        errors.push(ValidationError::InvalidRange {
            field: "times_seen",
            id: motif.motif_id.clone(),
            message: "times_seen must be >= distinct_runs".to_string(),
        });
    }

    if motif.times_seen < motif.distinct_traces {
        errors.push(ValidationError::InvalidRange {
            field: "times_seen",
            id: motif.motif_id.clone(),
            message: "times_seen must be >= distinct_traces".to_string(),
        });
    }

    if motif.max_severity > 5 {
        errors.push(ValidationError::InvalidRange {
            field: "max_severity",
            id: motif.motif_id.clone(),
            message: "max_severity must be in 0..=5".to_string(),
        });
    }

    if let Some(avg_purity) = motif.avg_purity {
        if !(0.0..=1.0).contains(&avg_purity) {
            errors.push(ValidationError::InvalidRange {
                field: "avg_purity",
                id: motif.motif_id.clone(),
                message: "avg_purity must be in 0.0..=1.0".to_string(),
            });
        }
    }
}

pub fn validate_anti_morphism(anti: &AntiMorphismClass, errors: &mut Vec<ValidationError>) {
    if anti.record_type != RecordType::AntiMorphismClass {
        errors.push(ValidationError::WrongRecordType {
            expected: RecordType::AntiMorphismClass,
            found: anti.record_type.clone(),
            id: anti.anti_morphism_id.clone(),
        });
    }

    require_non_empty(
        &anti.anti_morphism_id,
        "anti_morphism_id",
        &anti.anti_morphism_id,
        errors,
    );
    require_non_empty(
        &anti.display_name,
        "display_name",
        &anti.anti_morphism_id,
        errors,
    );
    require_non_empty(&anti.subdomain, "subdomain", &anti.anti_morphism_id, errors);
    require_non_empty(
        &anti.failure_class,
        "failure_class",
        &anti.anti_morphism_id,
        errors,
    );
    require_non_empty(
        &anti.failure_code,
        "failure_code",
        &anti.anti_morphism_id,
        errors,
    );
    require_non_empty(
        &anti.description,
        "description",
        &anti.anti_morphism_id,
        errors,
    );

    if anti.times_seen < anti.distinct_runs {
        errors.push(ValidationError::InvalidRange {
            field: "times_seen",
            id: anti.anti_morphism_id.clone(),
            message: "times_seen must be >= distinct_runs".to_string(),
        });
    }

    if anti.times_seen < anti.distinct_traces {
        errors.push(ValidationError::InvalidRange {
            field: "times_seen",
            id: anti.anti_morphism_id.clone(),
            message: "times_seen must be >= distinct_traces".to_string(),
        });
    }

    if anti.severity_summary.max > 5 {
        errors.push(ValidationError::InvalidRange {
            field: "severity_summary.max",
            id: anti.anti_morphism_id.clone(),
            message: "max must be in 0..=5".to_string(),
        });
    }

    if anti.score < 0.0 {
        errors.push(ValidationError::InvalidRange {
            field: "score",
            id: anti.anti_morphism_id.clone(),
            message: "score must be >= 0".to_string(),
        });
    }

    if anti.times_seen < anti.minimum_recurrence_required
        && anti.pharmacy_status == PharmacyStatus::Admitted
    {
        errors.push(ValidationError::InvalidState {
            id: anti.anti_morphism_id.clone(),
            message: "cannot admit anti-morphism before minimum recurrence is met".to_string(),
        });
    }

    match anti.operatorizability {
        Operatorizability::DiagnosticOnly => {
            if anti.runtime_action == RuntimeAction::Repair {
                errors.push(ValidationError::InvalidState {
                    id: anti.anti_morphism_id.clone(),
                    message: "diagnostic_only anti-morphism cannot use runtime_action=repair"
                        .to_string(),
                });
            }

            if !anti.candidate_operator_ids.is_empty() {
                errors.push(ValidationError::InvalidState {
                    id: anti.anti_morphism_id.clone(),
                    message: "diagnostic_only anti-morphism must not have candidate operators"
                        .to_string(),
                });
            }
        }
        Operatorizability::Repairable => {}
        Operatorizability::OfflineSynthesisOnly => {
            if anti.runtime_action == RuntimeAction::Repair {
                errors.push(ValidationError::InvalidState {
                    id: anti.anti_morphism_id.clone(),
                    message: "offline_synthesis_only anti-morphism cannot repair at runtime"
                        .to_string(),
                });
            }
        }
    }

    if anti.pharmacy_status == PharmacyStatus::Admitted
        && anti.evidence_strength == EvidenceStrength::Weak
    {
        errors.push(ValidationError::InvalidState {
            id: anti.anti_morphism_id.clone(),
            message: "admitted anti-morphism cannot have weak evidence".to_string(),
        });
    }
}

pub fn validate_operator_registry_entry(
    op: &OperatorRegistryEntry,
    errors: &mut Vec<ValidationError>,
) {
    if op.record_type != RecordType::OperatorRegistryEntry {
        errors.push(ValidationError::WrongRecordType {
            expected: RecordType::OperatorRegistryEntry,
            found: op.record_type.clone(),
            id: op.operator_id.clone(),
        });
    }

    require_non_empty(&op.operator_id, "operator_id", &op.operator_id, errors);
    require_non_empty(&op.display_name, "display_name", &op.operator_id, errors);

    if op.domain_scope.is_empty() {
        errors.push(ValidationError::EmptyField {
            field: "domain_scope",
            id: op.operator_id.clone(),
        });
    }

    if op.preconditions.is_empty() {
        errors.push(ValidationError::EmptyField {
            field: "preconditions",
            id: op.operator_id.clone(),
        });
    }

    if op.postconditions.is_empty() {
        errors.push(ValidationError::EmptyField {
            field: "postconditions",
            id: op.operator_id.clone(),
        });
    }

    validate_admission_basis(&op.operator_id, &op.admission_basis, errors);

    if op.runtime_admitted && op.pharmacy_status != PharmacyStatus::Admitted {
        errors.push(ValidationError::InvalidState {
            id: op.operator_id.clone(),
            message: "runtime_admitted operator must have pharmacy_status=admitted".to_string(),
        });
    }

    if op.runtime_admitted && !op.deterministic {
        errors.push(ValidationError::InvalidState {
            id: op.operator_id.clone(),
            message: "runtime_admitted operator must be deterministic".to_string(),
        });
    }

    if op.runtime_admitted && op.operator_type == OperatorType::Reducer && !op.idempotent {
        errors.push(ValidationError::InvalidState {
            id: op.operator_id.clone(),
            message: "runtime_admitted reducer must be idempotent".to_string(),
        });
    }
}

fn validate_admission_basis(
    operator_id: &str,
    basis: &AdmissionBasis,
    errors: &mut Vec<ValidationError>,
) {
    if basis.answer_preservation_pass_rate < 0.0 || basis.answer_preservation_pass_rate > 1.0 {
        errors.push(ValidationError::InvalidRange {
            field: "admission_basis.answer_preservation_pass_rate",
            id: operator_id.to_string(),
            message: "must be in 0.0..=1.0".to_string(),
        });
    }

    if basis.phi_non_increasing_pass_rate < 0.0 || basis.phi_non_increasing_pass_rate > 1.0 {
        errors.push(ValidationError::InvalidRange {
            field: "admission_basis.phi_non_increasing_pass_rate",
            id: operator_id.to_string(),
            message: "must be in 0.0..=1.0".to_string(),
        });
    }
}

fn validate_cross_references(catalog: &Catalog, errors: &mut Vec<ValidationError>) {
    let observation_ids: BTreeSet<&str> = catalog
        .observations
        .iter()
        .map(|o| o.observation_id.as_str())
        .collect();

    let anti_by_id: BTreeMap<&str, &AntiMorphismClass> = catalog
        .anti_morphisms
        .iter()
        .map(|a| (a.anti_morphism_id.as_str(), a))
        .collect();

    let op_by_id: BTreeMap<&str, &OperatorRegistryEntry> = catalog
        .operator_registry
        .iter()
        .map(|o| (o.operator_id.as_str(), o))
        .collect();

    for motif in &catalog.motif_clusters {
        for obs_id in &motif.example_observation_ids {
            if !observation_ids.contains(obs_id.as_str()) {
                errors.push(ValidationError::InvalidReference {
                    field: "example_observation_ids",
                    id: motif.motif_id.clone(),
                    reference: obs_id.clone(),
                });
            }
        }
    }

    for anti in &catalog.anti_morphisms {
        for obs_id in &anti.evidence_observation_ids {
            if !observation_ids.contains(obs_id.as_str()) {
                errors.push(ValidationError::InvalidReference {
                    field: "evidence_observation_ids",
                    id: anti.anti_morphism_id.clone(),
                    reference: obs_id.clone(),
                });
            }
        }

        for op_id in &anti.candidate_operator_ids {
            let Some(op) = op_by_id.get(op_id.as_str()) else {
                errors.push(ValidationError::InvalidReference {
                    field: "candidate_operator_ids",
                    id: anti.anti_morphism_id.clone(),
                    reference: op_id.clone(),
                });
                continue;
            };

            if anti.operatorizability != Operatorizability::Repairable {
                errors.push(ValidationError::InvalidState {
                    id: anti.anti_morphism_id.clone(),
                    message: format!(
                        "non-repairable anti-morphism must not reference operator {}",
                        op.operator_id
                    ),
                });
            }

            if !op
                .targets_anti_morphism_ids
                .contains(&anti.anti_morphism_id)
            {
                errors.push(ValidationError::InvalidState {
                    id: anti.anti_morphism_id.clone(),
                    message: format!(
                        "candidate operator {} does not target this anti-morphism",
                        op.operator_id
                    ),
                });
            }

            if !op.domain_scope.contains(&anti.domain) {
                errors.push(ValidationError::CrossDomainMismatch {
                    id: anti.anti_morphism_id.clone(),
                    message: format!(
                        "operator {} domain_scope does not include anti-morphism domain {:?}",
                        op.operator_id, anti.domain
                    ),
                });
            }
        }
    }

    for op in &catalog.operator_registry {
        for anti_id in &op.targets_anti_morphism_ids {
            let Some(anti) = anti_by_id.get(anti_id.as_str()) else {
                errors.push(ValidationError::InvalidReference {
                    field: "targets_anti_morphism_ids",
                    id: op.operator_id.clone(),
                    reference: anti_id.clone(),
                });
                continue;
            };

            if anti.operatorizability != Operatorizability::Repairable {
                errors.push(ValidationError::InvalidState {
                    id: op.operator_id.clone(),
                    message: format!(
                        "operator targets non-repairable anti-morphism {}",
                        anti.anti_morphism_id
                    ),
                });
            }

            if !op.domain_scope.contains(&anti.domain) {
                errors.push(ValidationError::CrossDomainMismatch {
                    id: op.operator_id.clone(),
                    message: format!(
                        "operator domain_scope {:?} does not cover target anti-morphism domain {:?}",
                        op.domain_scope, anti.domain
                    ),
                });
            }
        }

        if op.runtime_admitted {
            for anti_id in &op.targets_anti_morphism_ids {
                if let Some(anti) = anti_by_id.get(anti_id.as_str()) {
                    if anti.runtime_action != RuntimeAction::Repair {
                        errors.push(ValidationError::InvalidState {
                            id: op.operator_id.clone(),
                            message: format!(
                                "runtime-admitted operator targets anti-morphism {} whose runtime_action is not repair",
                                anti.anti_morphism_id
                            ),
                        });
                    }
                }
            }
        }
    }
}

fn require_non_empty(
    value: &str,
    field: &'static str,
    id: &str,
    errors: &mut Vec<ValidationError>,
) {
    if value.trim().is_empty() {
        errors.push(ValidationError::EmptyField {
            field,
            id: id.to_string(),
        });
    }
}
