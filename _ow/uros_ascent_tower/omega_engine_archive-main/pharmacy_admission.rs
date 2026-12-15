use crate::obstruction_engine::runtime::pharmacy_catalog::{
    AntiMorphismClass, Domain, EvidenceStrength, MotifCluster, OperatorRegistryEntry, OperatorType,
    Operatorizability, PharmacyStatus, RecognitionRule, RecognitionRuleKind, RecordType,
    RuntimeAction, SeveritySummary, SourceSystem,
};
use chrono::Utc;
use std::collections::BTreeSet;

#[derive(Debug, Clone)]
pub struct AdmissionThresholds {
    pub minimum_recurrence_required: u32,
    pub minimum_distinct_runs: u32,
    pub minimum_distinct_traces: u32,
    pub minimum_answer_preservation_pass_rate: f64,
    pub minimum_phi_non_increasing_pass_rate: f64,
    pub minimum_times_validated: u32,
}

impl Default for AdmissionThresholds {
    fn default() -> Self {
        Self {
            minimum_recurrence_required: 3,
            minimum_distinct_runs: 3,
            minimum_distinct_traces: 3,
            minimum_answer_preservation_pass_rate: 1.0,
            minimum_phi_non_increasing_pass_rate: 1.0,
            minimum_times_validated: 3,
        }
    }
}

#[derive(Debug, Clone)]
pub enum NormalizationDecision {
    Reject { reason: String },
    Candidate { anti_morphism: AntiMorphismClass },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OperatorAdmissionDecision {
    Reject { reason: String },
    Candidate { operator_id: String },
    Admit { operator_id: String },
}

pub fn evaluate_motif_for_normalization(
    motif: &MotifCluster,
    thresholds: &AdmissionThresholds,
) -> NormalizationDecision {
    if motif.times_seen < thresholds.minimum_recurrence_required {
        return NormalizationDecision::Reject {
            reason: "times_seen below minimum recurrence threshold".to_string(),
        };
    }

    if motif.distinct_runs < thresholds.minimum_distinct_runs {
        return NormalizationDecision::Reject {
            reason: "distinct_runs below threshold".to_string(),
        };
    }

    if motif.distinct_traces < thresholds.minimum_distinct_traces {
        return NormalizationDecision::Reject {
            reason: "distinct_traces below threshold".to_string(),
        };
    }

    let anti = synthesize_anti_morphism_from_motif(motif, thresholds.minimum_recurrence_required);
    NormalizationDecision::Candidate {
        anti_morphism: anti,
    }
}

pub fn synthesize_anti_morphism_from_motif(
    motif: &MotifCluster,
    minimum_recurrence_required: u32,
) -> AntiMorphismClass {
    let operatorizability = infer_operatorizability(motif.domain.clone(), &motif.failure_class);
    let runtime_action = infer_runtime_action(&operatorizability);
    let pharmacy_status = infer_pharmacy_status(&operatorizability);
    let evidence_strength = infer_evidence_strength(motif.times_seen, minimum_recurrence_required);

    let anti_morphism_id = format!(
        "am_{}_{}_v1",
        domain_slug(&motif.domain),
        slugify(&motif.failure_class)
    );

    let mut dominant_failure_modes = motif.failure_mode_distribution.iter().collect::<Vec<_>>();
    dominant_failure_modes.sort_by(|a, b| b.1.cmp(a.1).then_with(|| a.0.cmp(b.0)));

    let dominant_failure_modes = dominant_failure_modes
        .into_iter()
        .take(3)
        .map(|(k, _)| k.clone())
        .collect::<Vec<_>>();

    let candidate_operator_ids =
        infer_candidate_operator_ids(&operatorizability, &motif.failure_class);

    AntiMorphismClass {
        record_type: RecordType::AntiMorphismClass,
        anti_morphism_id,
        display_name: motif.display_name.clone(),
        domain: motif.domain.clone(),
        subdomain: motif.subdomain.clone(),
        failure_class: motif.failure_class.clone(),
        failure_code: motif.failure_code.clone(),
        description: default_description(&motif.domain, &motif.failure_class),
        times_seen: motif.times_seen,
        distinct_runs: motif.distinct_runs,
        distinct_traces: motif.distinct_traces,
        first_seen_at: motif.first_seen_at,
        last_seen_at: motif.last_seen_at,
        severity_summary: SeveritySummary {
            avg: motif.avg_severity,
            max: motif.max_severity,
        },
        score: compute_score(motif),
        topology_signatures: vec![motif.topology_signature.clone()],
        dominant_failure_modes,
        evidence_observation_ids: motif.example_observation_ids.clone(),
        source_systems: dedupe_sources(&motif.source_systems),
        recognition_rule: RecognitionRule {
            kind: RecognitionRuleKind::TopologySignatureMatcher,
            version: "1.0.0".to_string(),
            requires: vec![
                "domain-consistent motif cluster".to_string(),
                "stable failure class".to_string(),
                "minimum recurrence threshold met".to_string(),
            ],
        },
        minimum_recurrence_required,
        evidence_strength,
        operatorizability,
        candidate_operator_ids,
        runtime_action,
        pharmacy_status,
        notes: None,
        created_at: Utc::now(),
        updated_at: Utc::now(),
    }
}

pub fn evaluate_operator_for_admission(
    operator: &OperatorRegistryEntry,
    targeted_anti_morphisms: &[&AntiMorphismClass],
    thresholds: &AdmissionThresholds,
) -> OperatorAdmissionDecision {
    if targeted_anti_morphisms.is_empty() {
        return OperatorAdmissionDecision::Reject {
            reason: "operator targets no anti-morphisms".to_string(),
        };
    }

    if !operator.deterministic {
        return OperatorAdmissionDecision::Reject {
            reason: "operator is not deterministic".to_string(),
        };
    }

    if operator.operator_type == OperatorType::Reducer && !operator.idempotent {
        return OperatorAdmissionDecision::Reject {
            reason: "reducer must be idempotent".to_string(),
        };
    }

    if operator.admission_basis.times_validated < thresholds.minimum_times_validated {
        return OperatorAdmissionDecision::Candidate {
            operator_id: operator.operator_id.clone(),
        };
    }

    if operator.admission_basis.answer_preservation_pass_rate
        < thresholds.minimum_answer_preservation_pass_rate
    {
        return OperatorAdmissionDecision::Reject {
            reason: "answer preservation pass rate below threshold".to_string(),
        };
    }

    if operator.admission_basis.phi_non_increasing_pass_rate
        < thresholds.minimum_phi_non_increasing_pass_rate
    {
        return OperatorAdmissionDecision::Reject {
            reason: "phi non-increasing pass rate below threshold".to_string(),
        };
    }

    for anti in targeted_anti_morphisms {
        if anti.operatorizability != Operatorizability::Repairable {
            return OperatorAdmissionDecision::Reject {
                reason: format!(
                    "targets non-repairable anti-morphism {}",
                    anti.anti_morphism_id
                ),
            };
        }

        if anti.times_seen < anti.minimum_recurrence_required {
            return OperatorAdmissionDecision::Candidate {
                operator_id: operator.operator_id.clone(),
            };
        }

        if !operator.domain_scope.contains(&anti.domain) {
            return OperatorAdmissionDecision::Reject {
                reason: format!(
                    "domain scope does not include anti-morphism domain {:?}",
                    anti.domain
                ),
            };
        }
    }

    OperatorAdmissionDecision::Admit {
        operator_id: operator.operator_id.clone(),
    }
}

pub fn promote_operator_if_admissible(
    operator: &mut OperatorRegistryEntry,
    targeted_anti_morphisms: &[&AntiMorphismClass],
    thresholds: &AdmissionThresholds,
) -> OperatorAdmissionDecision {
    let decision = evaluate_operator_for_admission(operator, targeted_anti_morphisms, thresholds);

    match &decision {
        OperatorAdmissionDecision::Admit { .. } => {
            operator.runtime_admitted = true;
            operator.pharmacy_status = PharmacyStatus::Admitted;
        }
        OperatorAdmissionDecision::Candidate { .. } => {
            operator.runtime_admitted = false;
            operator.pharmacy_status = PharmacyStatus::Candidate;
        }
        OperatorAdmissionDecision::Reject { .. } => {
            operator.runtime_admitted = false;
            operator.pharmacy_status = PharmacyStatus::Rejected;
        }
    }

    decision
}

pub fn normalize_repairable_motifs(
    motifs: &[MotifCluster],
    thresholds: &AdmissionThresholds,
) -> Vec<AntiMorphismClass> {
    motifs
        .iter()
        .filter_map(
            |motif| match evaluate_motif_for_normalization(motif, thresholds) {
                NormalizationDecision::Candidate { anti_morphism } => Some(anti_morphism),
                NormalizationDecision::Reject { .. } => None,
            },
        )
        .collect()
}

fn infer_operatorizability(domain: Domain, failure_class: &str) -> Operatorizability {
    match domain {
        Domain::Structural => Operatorizability::Repairable,
        Domain::Semantic => Operatorizability::DiagnosticOnly,
        Domain::Formal => Operatorizability::OfflineSynthesisOnly,
        Domain::Computational => {
            if failure_class == "parse_error" {
                Operatorizability::OfflineSynthesisOnly
            } else {
                Operatorizability::DiagnosticOnly
            }
        }
        Domain::Policy => Operatorizability::DiagnosticOnly,
        Domain::Topological => Operatorizability::OfflineSynthesisOnly,
    }
}

fn infer_runtime_action(operatorizability: &Operatorizability) -> RuntimeAction {
    match operatorizability {
        Operatorizability::Repairable => RuntimeAction::Repair,
        Operatorizability::DiagnosticOnly => RuntimeAction::Block,
        Operatorizability::OfflineSynthesisOnly => RuntimeAction::ObserveOnly,
    }
}

fn infer_pharmacy_status(operatorizability: &Operatorizability) -> PharmacyStatus {
    match operatorizability {
        Operatorizability::Repairable => PharmacyStatus::Candidate,
        Operatorizability::DiagnosticOnly => PharmacyStatus::ObserveOnly,
        Operatorizability::OfflineSynthesisOnly => PharmacyStatus::ObserveOnly,
    }
}

fn infer_evidence_strength(times_seen: u32, minimum_recurrence_required: u32) -> EvidenceStrength {
    if times_seen < minimum_recurrence_required {
        EvidenceStrength::Weak
    } else if times_seen == minimum_recurrence_required {
        EvidenceStrength::ThresholdMet
    } else if times_seen >= minimum_recurrence_required * 2 {
        EvidenceStrength::AdmittedThresholdMet
    } else {
        EvidenceStrength::Strong
    }
}

fn infer_candidate_operator_ids(
    operatorizability: &Operatorizability,
    failure_class: &str,
) -> Vec<String> {
    if *operatorizability != Operatorizability::Repairable {
        return vec![];
    }

    match failure_class {
        "duplicate_derivation_tail" | "redundant_restatement" => {
            vec!["op_delete_redundant_step_v1".to_string()]
        }
        "dead_branch" | "unreferenced_branch" => {
            vec!["op_drop_unreferenced_branch_v1".to_string()]
        }
        "dependency_disorder" => {
            vec!["op_reorder_independent_steps_v1".to_string()]
        }
        "equivalent_expression_drift" => {
            vec!["op_normalize_equivalent_expression_v1".to_string()]
        }
        "linear_chain_verbosity" => {
            vec!["op_contract_linear_chain_v1".to_string()]
        }
        _ => vec![],
    }
}

fn default_description(domain: &Domain, failure_class: &str) -> String {
    match (domain, failure_class) {
        (Domain::Structural, "dead_branch") | (Domain::Structural, "unreferenced_branch") => {
            "A subgraph not reachable from the final answer support set.".to_string()
        }
        (Domain::Structural, "duplicate_derivation_tail") => {
            "A repeated derivation suffix contributing no unique support.".to_string()
        }
        (Domain::Structural, "dependency_disorder") => {
            "A locally valid set of steps presented in an order that obscures dependencies."
                .to_string()
        }
        (Domain::Structural, "equivalent_expression_drift") => {
            "Equivalent expressions appear in non-canonical forms, producing fake mismatch."
                .to_string()
        }
        (Domain::Structural, "linear_chain_verbosity") => {
            "A strictly linear chain contains compressible intermediate verbosity.".to_string()
        }
        (Domain::Semantic, "false_lemma") => {
            "A false intermediate claim is introduced and then used as support.".to_string()
        }
        _ => format!(
            "Normalized anti-morphism for failure class '{}'.",
            failure_class
        ),
    }
}

fn compute_score(motif: &MotifCluster) -> f64 {
    let domain_weight = match motif.domain {
        Domain::Semantic => 1.5,
        Domain::Formal => 1.5,
        Domain::Topological => 1.3,
        Domain::Computational => 1.2,
        Domain::Policy => 1.4,
        Domain::Structural => 1.0,
    };

    let spread_weight =
        1.0 + ((motif.distinct_runs as f64 + motif.distinct_traces as f64) / 20.0).min(1.0);

    motif.times_seen as f64 * motif.avg_severity.max(0.1) * domain_weight * spread_weight
}

fn dedupe_sources(sources: &[SourceSystem]) -> Vec<SourceSystem> {
    let set: BTreeSet<_> = sources.iter().cloned().collect();
    set.into_iter().collect()
}

fn domain_slug(domain: &Domain) -> &'static str {
    match domain {
        Domain::Semantic => "sem",
        Domain::Structural => "struct",
        Domain::Formal => "form",
        Domain::Computational => "comp",
        Domain::Policy => "pol",
        Domain::Topological => "top",
    }
}

fn slugify(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut prev_us = false;

    for ch in s.chars() {
        let lc = ch.to_ascii_lowercase();
        let keep = lc.is_ascii_alphanumeric();

        if keep {
            out.push(lc);
            prev_us = false;
        } else if !prev_us {
            out.push('_');
            prev_us = true;
        }
    }

    out.trim_matches('_').to_string()
}
