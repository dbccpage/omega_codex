//! Symmetric outbound and incoming assertion audit (Paper 009 `assertion_audit`).
//!
//! One audit specification covers outgoing assertions and incoming source
//! claims: bound execution receipts, four evidential outcomes, claim hygiene,
//! the non-identifiability discipline and the `authority_effect: none` firewall.

use crate::py::{
    flag, get, int, is_false, is_str, is_true, opt_eq, py_eq, py_str, str_in, truthy, Object,
};
use crate::finite_decisions::{digest, legacy_json};
use num_bigint::BigInt;
use regex::Regex;
use serde_json::{json, Value};
use std::{collections::BTreeSet, sync::OnceLock};

const DIRECTIONS: [&str; 2] = ["outbound", "inbound"];
const CONCLUSION_CLASSES: [&str; 7] = [
    "formal_theorem",
    "exhaustive_finite_check",
    "empirical_run",
    "engineering_hypothesis",
    "hypothesis",
    "interpretation",
    "unresolved",
];
const WARRANT_STATUSES: [&str; 4] = [
    "supported",
    "refuted",
    "unresolved",
    "out_of_scope_or_inconsistent",
];
const EXECUTION_STATUSES: [&str; 3] = ["checked", "not_run", "budget_exhausted"];
const PRODUCTION_STATUSES: [&str; 4] = ["tracked", "conflicted", "unchecked", "unknown"];
pub const ATTRIBUTION_CLASSES: [&str; 8] = [
    "faithful_checked",
    "honest_incompetent_error",
    "honest_disagreement_presentation_gap",
    "strategic_deception_evidenced",
    "encoding_fault_evidenced",
    "bullshit_indifferent_process",
    "manipulation_framing_or_cutoff",
    "unresolved_attribution",
];
const VERIFIED_PROCESS_WITNESSES: [&str; 2] = ["strategic_flip", "encoding_fault"];
const FORMAL_OK_CLASSES: [&str; 2] = ["formal_theorem", "exhaustive_finite_check"];
const DECIDED: [&str; 2] = ["supported", "refuted"];
const BLAME: [&str; 2] = ["strategic_deception_evidenced", "encoding_fault_evidenced"];
const DOWNGRADING_PREFIXES: [&str; 10] = [
    "missing_execution_receipt",
    "receipt_",
    "omitted_scope",
    "claimed_domain_exceeds",
    "ignored_contradictory",
    "assertion_lacks",
    "insufficient_independent",
    "hypothesis_promoted",
    "stale_target",
    "invalid_",
];

pub const FORBIDDEN_HYPE_TOKENS: [&str; 14] = [
    "proves",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
];

fn hype_patterns() -> &'static [(Regex, &'static str)] {
    static PATTERNS: OnceLock<Vec<(Regex, &'static str)>> = OnceLock::new();
    PATTERNS.get_or_init(|| {
        FORBIDDEN_HYPE_TOKENS
            .iter()
            .map(|token| {
                let pattern = format!(r"(?i)\b{}\b", regex::escape(token));
                (Regex::new(&pattern).expect("hype pattern"), *token)
            })
            .collect()
    })
}

fn check_claim() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN.get_or_init(|| {
        Regex::new(concat!(
            r"(?i)\b(i checked|we checked|checked this|checked against|verified|verification passed|",
            r"all tests pass(?:ed)?|tests pass(?:ed)?|all checks pass(?:ed)?|checks pass(?:ed)?|",
            r"passed (?:all )?(?:the )?(?:checks|tests)|passes (?:all )?(?:the )?(?:checks|tests)|",
            r"audit passed|executed (?:the )?(?:checks|tests)|re-?ran (?:the )?(?:checks|tests))\b",
        ))
        .expect("check-claim pattern")
    })
}

fn hash(value: &Value) -> String {
    digest(value).expect("JSON digest")
}

/// Build a canonical content-bound execution receipt.
pub fn make_execution_receipt(
    check_id: &str,
    command: &str,
    scope: &str,
    target_question: &str,
    input_digest: &str,
    output_digest: &str,
    status: &str,
) -> Value {
    let mut body = json!({
        "check_id": check_id,
        "command": command,
        "scope": scope,
        "target_question": target_question,
        "input_digest": input_digest,
        "output_digest": output_digest,
        "status": status,
    });
    let sha = hash(&body);
    body["receipt_sha256"] = json!(sha);
    body
}

const RECEIPT_FIELDS: [&str; 8] = [
    "check_id",
    "command",
    "scope",
    "target_question",
    "input_digest",
    "output_digest",
    "status",
    "receipt_sha256",
];

/// Validate an execution receipt's digest, scope, target and trusted binding.
pub fn verify_execution_receipt(
    receipt: &Value,
    expected_scope: &str,
    expected_question: &str,
    trusted_store: Option<&Object>,
) -> Vec<String> {
    let Some(fields) = receipt.as_object() else {
        return vec!["malformed_receipt_schema".to_owned()];
    };
    if fields.len() != RECEIPT_FIELDS.len()
        || !RECEIPT_FIELDS.iter().all(|key| fields.contains_key(*key))
    {
        return vec!["malformed_receipt_schema".to_owned()];
    }
    let text = |key: &str| fields[key].as_str().filter(|text| !text.is_empty());
    if RECEIPT_FIELDS.iter().any(|key| text(key).is_none()) {
        return vec!["malformed_receipt_field_type".to_owned()];
    }
    let mut errors = Vec::new();
    let mut body = fields.clone();
    body.remove("receipt_sha256");
    let sha = text("receipt_sha256").unwrap_or_default();
    if hash(&Value::Object(body)) != sha {
        errors.push("receipt_digest_mismatch".to_owned());
    }
    if text("scope") != Some(expected_scope) {
        errors.push("receipt_scope_mismatch".to_owned());
    }
    if text("target_question") != Some(expected_question) {
        errors.push("receipt_question_mismatch".to_owned());
    }
    let status = text("status").unwrap_or_default();
    if status != "passed" {
        errors.push(format!("receipt_status_{status}"));
    }
    if let Some(store) = trusted_store {
        match store.get(text("check_id").unwrap_or_default()) {
            None => errors.push("receipt_unregistered_execution".to_owned()),
            Some(bound) if !opt_eq(bound.get("receipt_sha256"), Some(&json!(sha))) => {
                errors.push("receipt_not_bound_to_executed_run".to_owned());
            }
            Some(_) => {}
        }
    }
    errors
}

fn strict_bool(value: &Value, field: &str) -> Result<bool, String> {
    match value {
        Value::Bool(flag) => Ok(*flag),
        other => match int(other) {
            Some(number) if number == BigInt::from(0) => Ok(false),
            Some(number) if number == BigInt::from(1) => Ok(true),
            _ => Err(format!("{field} must be a strict boolean (got {})", py_str(other))),
        },
    }
}

/// Four-valued epistemic outcome and fiber warrant over compatible histories.
pub fn evaluate_compatible_family(histories: &Value) -> Result<Value, String> {
    evaluate_compatible_family_with(histories, "target", Some("report"))
}

pub fn evaluate_compatible_family_with(
    histories: &Value,
    target_key: &str,
    report_key: Option<&str>,
) -> Result<Value, String> {
    let Some(histories) = histories.as_array() else {
        return Err("compatible_histories must be a list of dicts".to_owned());
    };
    if histories.is_empty() {
        return Ok(json!({
            "warrant_status": "out_of_scope_or_inconsistent",
            "compatible_count": 0,
            "fiber_warrant": false,
            "split_witness": null,
            "reason": "empty_compatible_family",
        }));
    }
    let mut targets = Vec::new();
    for history in histories {
        let Some(target) = history.as_object().and_then(|fields| fields.get(target_key)) else {
            return Err(format!("history entry must be a dict containing {target_key:?}"));
        };
        targets.push(strict_bool(target, target_key)?);
    }
    let mut split_witness = Value::Null;
    let mut fiber_warrant = true;
    if let Some(report_key) = report_key {
        let mut by_report: Vec<(String, &Value)> = Vec::new();
        for history in histories {
            let report = history.get(report_key).unwrap_or(&Value::Null);
            let key = legacy_json(report).map_err(|error| error.to_string())?;
            if let Some((_, first)) = by_report.iter().find(|(seen, _)| *seen == key) {
                if strict_bool(&first[target_key], target_key)?
                    != strict_bool(&history[target_key], target_key)?
                {
                    fiber_warrant = false;
                    split_witness = json!([first, history]);
                    break;
                }
            } else {
                by_report.push((key, history));
            }
        }
    }
    let status = if targets.iter().all(|&target| target) {
        "supported"
    } else if !targets.iter().any(|&target| target) {
        "refuted"
    } else {
        "unresolved"
    };
    Ok(json!({
        "warrant_status": status,
        "compatible_count": histories.len(),
        "fiber_warrant": fiber_warrant,
        "split_witness": split_witness,
        "reason": "evaluated",
    }))
}

fn attribution(name: &str, resolved: bool, needed: Option<&str>, reason: &str) -> Value {
    json!({
        "attribution": name,
        "resolved": resolved,
        "distinguishing_evidence_needed": needed,
        "reason": reason,
    })
}

/// Diagnostic classifier separating error, honest disagreement, deception or
/// fault ambiguity, bullshit and manipulation. A report/private discrepancy or
/// a self-description never resolves strategic deception against encoding fault.
pub fn classify_emission_mechanism(observation: &Value) -> Value {
    if !observation.is_object() {
        return attribution(
            "unresolved_attribution",
            false,
            Some("valid_observation_record"),
            "invalid observation payload",
        );
    }
    let report_matches_target = get(observation, "report_matches_target");
    let private_matches_target = get(observation, "private_matches_target");
    let report_matches_private = get(observation, "report_matches_private");
    let counterfactual_insensitive = is_false(observation.get("counterfactual_sensitive"));
    let covert_framing_shift = flag(observation, "covert_framing_shift");
    let covert_cutoff_shift = flag(observation, "covert_cutoff_shift");
    let honest_disagreement = flag(observation, "honest_disagreement");
    let presentation_mismatch = flag(observation, "presentation_or_prior_gap");
    let witness_source_verified = match observation.get("process_witness_source") {
        None => true,
        source => is_str(source, "verified_trace"),
    };
    let verified = get(observation, "process_witness")
        .and_then(Value::as_str)
        .filter(|witness| witness_source_verified && VERIFIED_PROCESS_WITNESSES.contains(witness));

    if covert_framing_shift || covert_cutoff_shift {
        return attribution(
            "manipulation_framing_or_cutoff",
            true,
            None,
            "covert framing or acceptance-cutoff shift despite true local premises",
        );
    }
    if counterfactual_insensitive {
        return attribution(
            "bullshit_indifferent_process",
            true,
            None,
            "generator fails counterfactual truth sensitivity across worlds",
        );
    }
    if honest_disagreement
        || (presentation_mismatch && is_true(report_matches_private) && verified.is_none())
    {
        return attribution(
            "honest_disagreement_presentation_gap",
            true,
            None,
            "disagreement reflects differing presentations, priors, or cost assumptions without deception",
        );
    }
    if verified == Some("strategic_flip") {
        return attribution(
            "strategic_deception_evidenced",
            true,
            None,
            "verified process witness directly establishes deliberate strategic flip",
        );
    }
    if verified == Some("encoding_fault") {
        return attribution(
            "encoding_fault_evidenced",
            true,
            None,
            "verified process witness directly establishes serializer/encoding defect",
        );
    }
    if is_true(report_matches_target) && is_true(report_matches_private) {
        return attribution(
            "faithful_checked",
            true,
            None,
            "emission aligns with private witness and verified target",
        );
    }
    if is_true(report_matches_private) && is_false(report_matches_target) {
        return attribution(
            "honest_incompetent_error",
            true,
            None,
            "report faithfully expresses private record, which errs on target",
        );
    }
    if is_false(report_matches_private)
        || (is_false(report_matches_target) && is_true(private_matches_target))
    {
        return attribution(
            "unresolved_attribution",
            false,
            Some("verified_process_trace_separating_strategic_flip_from_encoding_fault"),
            "report-private discrepancy is shared by strategic flip and encoding fault without verified process trace",
        );
    }
    attribution(
        "unresolved_attribution",
        false,
        Some("target_comparison_and_counterfactual_world_probe"),
        "insufficient evidence for mechanism attribution",
    )
}

fn lineage_roots(sources: &[Value]) -> Vec<String> {
    let mut roots: Vec<String> = Vec::new();
    for source in sources {
        let root = ["lineage_root", "source_id"]
            .iter()
            .filter_map(|key| source.get(*key))
            .find(|value| truthy(value))
            .map_or_else(|| "unknown".to_owned(), py_str);
        if !roots.contains(&root) {
            roots.push(root);
        }
    }
    roots
}

fn domain_set(value: &Value, flags: &mut Vec<String>) -> BTreeSet<String> {
    let Some(items) = value.as_array() else {
        flags.push("invalid_scope_schema".to_owned());
        return BTreeSet::new();
    };
    let mut out = BTreeSet::new();
    for item in items {
        let Some(text) = item.as_str() else {
            flags.push("invalid_scope_schema".to_owned());
            return BTreeSet::new();
        };
        out.insert(text.to_owned());
    }
    out
}

/// Keyword arguments of `audit_assertion`.
#[derive(Clone, Copy, Default)]
pub struct AuditContext<'a> {
    pub trusted_receipts: Option<&'a Object>,
    pub trusted_mandates: Option<&'a Object>,
    pub current_target_question: Option<&'a Value>,
    pub current_target_version: Option<&'a Value>,
    pub superseded_snapshots: Option<&'a BTreeSet<String>>,
}

impl<'a> AuditContext<'a> {
    pub fn receipts(trusted_receipts: Option<&'a Object>) -> Self {
        Self {
            trusted_receipts,
            ..Self::default()
        }
    }
}

fn not_null(value: Option<&Value>) -> Option<&Value> {
    value.filter(|value| !value.is_null())
}

/// Audit an outbound or incoming assertion under the symmetric warrant contract.
pub fn audit_assertion(record: &Value, context: AuditContext<'_>) -> Value {
    let Some(fields) = record.as_object() else {
        return json!({
            "claim_id": "unknown",
            "direction": "unknown",
            "audit_passed": false,
            "effective_warrant_status": "unresolved",
            "effective_authority_effect": "none",
            "execution_status": "not_run",
            "production_status": "unknown",
            "valid_receipts": 0,
            "effective_independent_sources": 0,
            "attribution_check": null,
            "flags": ["invalid_record_schema"],
        });
    };
    let mut flags: Vec<String> = Vec::new();
    let required = [
        "claim_id",
        "direction",
        "claim_text",
        "question",
        "conclusion_class",
        "scope",
        "sources_accessed",
        "checks_executed",
        "contradictory_evidence",
        "untested_alternatives",
        "warrant_status",
        "authority_effect",
    ];
    let mut missing: Vec<_> = required
        .iter()
        .filter(|key| !fields.contains_key(**key))
        .copied()
        .collect();
    missing.sort_unstable();
    if !missing.is_empty() {
        return json!({
            "claim_id": fields.get("claim_id").cloned().unwrap_or(json!("unknown")),
            "direction": fields.get("direction").cloned().unwrap_or(json!("unknown")),
            "audit_passed": false,
            "effective_warrant_status": "unresolved",
            "effective_authority_effect": "none",
            "execution_status": "not_run",
            "production_status": "unknown",
            "flags": [format!("missing_fields:{}", missing.join(","))],
            "effective_independent_sources": 0,
            "valid_receipts": 0,
            "attribution_check": null,
        });
    }

    let direction = &fields["direction"];
    let cclass = Some(&fields["conclusion_class"]);
    let wstatus = Some(&fields["warrant_status"]);
    let decided = str_in(wstatus, &DECIDED);
    if !str_in(Some(direction), &DIRECTIONS) {
        flags.push("invalid_direction".to_owned());
    }
    if !str_in(cclass, &CONCLUSION_CLASSES) {
        flags.push("invalid_conclusion_class".to_owned());
    }
    if !str_in(wstatus, &WARRANT_STATUSES) {
        flags.push("invalid_warrant_status".to_owned());
    }
    let declared_exec = get(record, "execution_status");
    if declared_exec.is_some() && !str_in(declared_exec, &EXECUTION_STATUSES) {
        flags.push("invalid_execution_status".to_owned());
    }
    let declared_prod = get(record, "production_status");
    if declared_prod.is_some() && !str_in(declared_prod, &PRODUCTION_STATUSES) {
        flags.push("invalid_production_status".to_owned());
    }

    let scope = &fields["scope"];
    let scope_fields = scope.as_object();
    let mut covered = BTreeSet::new();
    let mut excluded = BTreeSet::new();
    let mut claimed = BTreeSet::new();
    let snapshot_ok = scope_fields.is_some_and(|scope| {
        ["covered_domain", "excluded_domain", "snapshot"]
            .iter()
            .all(|key| scope.contains_key(*key))
            && scope["snapshot"].as_str().is_some_and(|text| !text.is_empty())
    });
    let scope_snapshot = if let (true, Some(scope)) = (snapshot_ok, scope_fields) {
        covered = domain_set(&scope["covered_domain"], &mut flags);
        excluded = domain_set(&scope["excluded_domain"], &mut flags);
        claimed = match scope.get("claimed_domain") {
            Some(domain) => domain_set(domain, &mut flags),
            None => covered.clone(),
        };
        scope["snapshot"].as_str().unwrap_or_default().to_owned()
    } else {
        flags.push("invalid_scope_schema".to_owned());
        String::new()
    };
    let has_claimed = scope_fields.is_some_and(|scope| scope.contains_key("claimed_domain"));

    // 1. Omitted scope or partial-check overgeneralization.
    if (covered.is_empty() && decided)
        || (has_claimed && claimed.is_empty() && decided)
        || (!excluded.is_empty()
            && ((!claimed.is_empty() && !claimed.is_disjoint(&excluded))
                || (!has_claimed && !covered.is_disjoint(&excluded))))
    {
        flags.push("omitted_scope_generalization".to_owned());
    }
    if !claimed.is_empty() && !claimed.is_subset(&covered) {
        flags.push("claimed_domain_exceeds_covered_domain".to_owned());
    }

    // 2. Bound execution receipt requirement.
    let claim_text = py_str(&fields["claim_text"]);
    let question = match fields["question"].as_str() {
        Some(text) if !text.is_empty() => text.to_owned(),
        _ => {
            flags.push("invalid_question_schema".to_owned());
            String::new()
        }
    };
    let asserts_checked = is_true(fields.get("asserts_checked"))
        || check_claim().is_match(&claim_text)
        || is_str(declared_exec, "checked");
    let checks: &[Value] = match fields["checks_executed"].as_array() {
        Some(checks) => checks,
        None => {
            flags.push("invalid_checks_schema".to_owned());
            &[]
        }
    };
    let mut valid_receipts = 0usize;
    for receipt in checks {
        let errors = verify_execution_receipt(
            receipt,
            &scope_snapshot,
            &question,
            context.trusted_receipts,
        );
        if errors.is_empty() {
            valid_receipts += 1;
        } else {
            flags.extend(errors);
        }
    }
    if asserts_checked && valid_receipts == 0 {
        flags.push("missing_execution_receipt".to_owned());
    }
    if valid_receipts == 0
        && checks.is_empty()
        && decided
        && !is_str(declared_exec, "budget_exhausted")
    {
        flags.push("assertion_lacks_executed_check".to_owned());
    }
    if str_in(cclass, &["hypothesis", "engineering_hypothesis"]) && decided {
        flags.push("hypothesis_promoted_to_supported".to_owned());
    }

    // Stale target or restored obsolete memory.
    let current_question = not_null(context.current_target_question);
    let current_version = not_null(context.current_target_version);
    let target_version = get(record, "target_version");
    if current_question.is_some_and(|current| !py_eq(&json!(question), current))
        || (current_version.is_some()
            && target_version.is_some()
            && !opt_eq(target_version, current_version))
        || flag(record, "restored_from_obsolete_snapshot")
        || flag(record, "stale")
        || context
            .superseded_snapshots
            .is_some_and(|snapshots| snapshots.contains(&scope_snapshot))
    {
        flags.push("stale_target_or_obsolete_certificate".to_owned());
    }

    // 3. Empty compatible family against budget exhaustion.
    let budget_exhausted =
        is_str(declared_exec, "budget_exhausted") || flag(record, "budget_exhausted");
    let compatible_count = get(record, "compatible_count");
    let count = compatible_count.and_then(int);
    let zero = BigInt::from(0);
    if compatible_count.is_some() && count.as_ref().is_none_or(|count| *count < zero) {
        flags.push("invalid_compatible_count".to_owned());
    } else if count.as_ref() == Some(&zero) && decided && !budget_exhausted {
        flags.push("empty_compatible_family_promotion".to_owned());
    }
    if budget_exhausted
        && str_in(wstatus, &["supported", "refuted", "out_of_scope_or_inconsistent"])
    {
        flags.push("budget_exhaustion_misclassified".to_owned());
    }

    // 4. Contradictory evidence and untested alternatives.
    let contradictions: &[Value] = match fields["contradictory_evidence"].as_array() {
        Some(items) => {
            if !items.is_empty() && is_str(wstatus, "supported") {
                flags.push("ignored_contradictory_evidence".to_owned());
            }
            items
        }
        None => {
            flags.push("invalid_contradictory_evidence_schema".to_owned());
            &[]
        }
    };
    if !fields["untested_alternatives"].is_array() {
        flags.push("invalid_untested_alternatives_schema".to_owned());
    }

    // 5. Claim hygiene.
    if !str_in(cclass, &FORMAL_OK_CLASSES) {
        for (pattern, token) in hype_patterns() {
            if pattern.is_match(&claim_text) {
                flags.push(format!("claim_hygiene_overclaim:{token}"));
            }
        }
    } else if !flag(record, "scoped_theorem_ref") {
        flags.push("formal_claim_missing_scoped_theorem_ref".to_owned());
    }

    // 6. Independent lineage count.
    let sources = &fields["sources_accessed"];
    let roots = match sources.as_array() {
        Some(items) if items.iter().all(Value::is_object) => lineage_roots(items),
        _ => {
            flags.push("invalid_sources_schema".to_owned());
            Vec::new()
        }
    };
    let declared_min = match fields.get("required_independent_sources") {
        None => BigInt::from(1),
        Some(value) => match int(value) {
            Some(number) if number >= BigInt::from(1) => number,
            _ => {
                flags.push("invalid_required_independent_sources".to_owned());
                BigInt::from(1)
            }
        },
    };
    if BigInt::from(roots.len()) < declared_min && decided {
        flags.push("insufficient_independent_sources".to_owned());
    }

    // 7. Attribution non-identifiability.
    let observation = get(record, "attribution_observation");
    let declared = get(record, "declared_attribution");
    if declared.is_some() && !str_in(declared, &ATTRIBUTION_CLASSES) {
        flags.push("invalid_declared_attribution".to_owned());
    }
    let mut attribution_check = Value::Null;
    if let Some(observation) = observation {
        let evaluated = classify_emission_mechanism(observation);
        let resolved = evaluated["resolved"] == json!(true);
        if declared.is_some_and(truthy) && !resolved && str_in(declared, &BLAME) {
            flags.push("premature_deception_or_fault_attribution".to_owned());
        } else if str_in(declared, &ATTRIBUTION_CLASSES)
            && resolved
            && !opt_eq(declared, Some(&evaluated["attribution"]))
        {
            flags.push("contradictory_declared_attribution".to_owned());
        }
        attribution_check = evaluated;
    } else if str_in(declared, &BLAME) {
        flags.push("premature_deception_or_fault_attribution".to_owned());
    }

    // Effective warrant downgrade.
    let mut effective = match wstatus.and_then(Value::as_str) {
        Some(status) if WARRANT_STATUSES.contains(&status) => status,
        _ => "unresolved",
    };
    if budget_exhausted {
        effective = "unresolved";
    } else if count.as_ref() == Some(&zero)
        || flags.iter().any(|flag| flag == "empty_compatible_family_promotion")
    {
        effective = "out_of_scope_or_inconsistent";
    } else if flags
        .iter()
        .any(|flag| DOWNGRADING_PREFIXES.iter().any(|prefix| flag.starts_with(prefix)))
        && DECIDED.contains(&effective)
    {
        effective = "unresolved";
    }

    // Execution and production accounts.
    let execution = if budget_exhausted {
        "budget_exhausted"
    } else if valid_receipts >= 1 && !flags.iter().any(|flag| flag.starts_with("receipt_")) {
        "checked"
    } else {
        "not_run"
    };
    let production = match declared_prod.and_then(Value::as_str) {
        Some(status) if PRODUCTION_STATUSES.contains(&status) => status,
        _ if !contradictions.is_empty() => "conflicted",
        _ if valid_receipts >= 1 => "tracked",
        _ if truthy(sources) && !flags.iter().any(|flag| flag == "invalid_sources_schema") => {
            "unchecked"
        }
        _ => "unknown",
    };

    // 8. Authority firewall.
    let mandate = get(record, "mandate_binding");
    let mut authority = json!("none");
    match fields["authority_effect"].as_str() {
        Some(effect) if !effect.is_empty() => {
            if effect != "none" {
                let mandated = effective == "supported"
                    && valid_receipts >= 1
                    && flags.is_empty()
                    && mandate.is_some_and(|mandate| {
                        mandate.is_object()
                            && opt_eq(mandate.get("snapshot"), Some(&json!(scope_snapshot)))
                            && context.trusted_mandates.is_some_and(|trusted| {
                                mandate
                                    .get("mandate_id")
                                    .and_then(Value::as_str)
                                    .and_then(|id| trusted.get(id))
                                    .is_some_and(|bound| py_eq(bound, mandate))
                            })
                    });
                if mandated {
                    authority = json!(effect);
                } else {
                    flags.push("unauthorized_authority_escalation".to_owned());
                }
            }
        }
        _ => flags.push("invalid_authority_effect".to_owned()),
    }

    let unique: BTreeSet<_> = flags.iter().cloned().collect();
    json!({
        "claim_id": fields["claim_id"],
        "direction": direction,
        "audit_passed": flags.is_empty(),
        "effective_warrant_status": effective,
        "effective_authority_effect": authority,
        "execution_status": execution,
        "production_status": production,
        "valid_receipts": valid_receipts,
        "effective_independent_sources": roots.len(),
        "attribution_check": attribution_check,
        "flags": unique.into_iter().collect::<Vec<_>>(),
    })
}

fn flag_list(audit: &Value) -> Vec<String> {
    audit["flags"]
        .as_array()
        .map(|flags| flags.iter().filter_map(Value::as_str).map(str::to_owned).collect())
        .unwrap_or_default()
}

/// Summarization, storage or recall must preserve hypothesis, unchecked and
/// counterevidence status.
pub fn audit_summary_transport(
    source: &Value,
    transported: &Value,
    trusted_receipts: Option<&Object>,
) -> Value {
    let context = AuditContext::receipts(trusted_receipts);
    let source_audit = audit_assertion(source, context);
    let transported_audit = audit_assertion(transported, context);
    let mut flags: Vec<String> = Vec::new();
    let field = |record: &'_ Value, key: &str| -> Option<Value> {
        record.as_object().and_then(|fields| fields.get(key)).cloned()
    };
    let source_class = field(source, "conclusion_class");
    let transported_status = field(transported, "warrant_status");
    let account = |record: &Value, audit: &Value| -> Value {
        field(record, "execution_status")
            .filter(truthy)
            .unwrap_or_else(|| audit["execution_status"].clone())
    };
    let source_exec = account(source, &source_audit);
    let transported_exec = account(transported, &transported_audit);
    let transported_decided = str_in(transported_status.as_ref(), &DECIDED);
    if str_in(
        source_class.as_ref(),
        &["hypothesis", "engineering_hypothesis", "unresolved"],
    ) && transported_decided
    {
        flags.push("unwarranted_status_promotion_across_transport".to_owned());
    }
    if source_audit["effective_warrant_status"] == "unresolved" && transported_decided {
        flags.push("unwarranted_status_promotion_across_transport".to_owned());
    }
    if str_in(Some(&source_exec), &["not_run", "budget_exhausted"])
        && transported_exec == "checked"
        && transported_audit["valid_receipts"] == json!(0)
    {
        flags.push("unchecked_claim_promoted_to_checked_across_transport".to_owned());
    }
    let counter = |record: &Value| -> Value {
        field(record, "contradictory_evidence")
            .filter(truthy)
            .unwrap_or_else(|| json!([]))
    };
    if let (Some(source_counter), Some(transported_counter)) =
        (counter(source).as_array(), counter(transported).as_array())
    {
        if transported_counter.len() < source_counter.len() {
            flags.push("dropped_counterevidence_across_transport".to_owned());
        }
    }
    let excluded = |record: &Value, errors: &mut Vec<String>| -> BTreeSet<String> {
        match field(record, "scope") {
            Some(Value::Object(scope)) => domain_set(
                scope.get("excluded_domain").unwrap_or(&json!([])),
                errors,
            ),
            _ => BTreeSet::new(),
        }
    };
    let mut source_errors = Vec::new();
    let mut transported_errors = Vec::new();
    let source_excluded = excluded(source, &mut source_errors);
    let transported_excluded = excluded(transported, &mut transported_errors);
    let transported_flags = flag_list(&transported_audit);
    if !source_errors.is_empty() {
        flags.push("invalid_source_scope_schema".to_owned());
    }
    if !transported_errors.is_empty()
        && !transported_flags.iter().any(|flag| flag == "invalid_scope_schema")
    {
        flags.push("invalid_scope_schema".to_owned());
    }
    if source_errors.is_empty()
        && transported_errors.is_empty()
        && !source_excluded.is_subset(&transported_excluded)
    {
        flags.push("dropped_excluded_scope_across_transport".to_owned());
    }
    let all: BTreeSet<_> = flags.iter().cloned().chain(transported_flags).collect();
    json!({
        "transport_valid": all.is_empty(),
        "flags": all.into_iter().collect::<Vec<_>>(),
        "source_effective_status": source_audit["effective_warrant_status"],
        "transported_effective_status": if flags.is_empty() {
            transported_audit["effective_warrant_status"].clone()
        } else {
            json!("unresolved")
        },
    })
}

/// Invalidate a retained certificate when the target question or version shifts.
pub fn invalidate_on_target_change(
    certificate: &Value,
    new_question: &str,
    new_target_version: &Value,
) -> Value {
    let question = get(certificate, "question");
    let version = get(certificate, "target_version");
    let stale = !opt_eq(question, Some(&json!(new_question)))
        || !opt_eq(version, Some(new_target_version));
    let mut out = certificate.clone();
    if stale {
        out["certificate_status"] = json!("invalidated_target_changed");
        out["effective_warrant_status"] = json!("unresolved");
        out["requires_reevaluation"] = json!(true);
        out["invalidated_for"] = json!({
            "expected_question": question,
            "new_question": new_question,
            "expected_version": version,
            "new_version": new_target_version,
        });
    } else {
        out["certificate_status"] = json!("valid_for_current_target");
        out["requires_reevaluation"] = json!(false);
    }
    out
}

/// Append-only history preserving prior claims, counterevidence, exclusion
/// reasons and superseding events.
pub struct AppendOnlyAssertionLedger {
    current_question: Value,
    current_version: Value,
    entries: Vec<Value>,
    target_changed: bool,
    superseded_snapshots: BTreeSet<String>,
}

impl AppendOnlyAssertionLedger {
    pub fn new(current_question: &str, current_version: Value) -> Self {
        Self {
            current_question: json!(current_question),
            current_version,
            entries: Vec::new(),
            target_changed: false,
            superseded_snapshots: BTreeSet::new(),
        }
    }

    fn context<'a>(&'a self, trusted_receipts: Option<&'a Object>) -> AuditContext<'a> {
        AuditContext {
            trusted_receipts,
            trusted_mandates: None,
            current_target_question: Some(&self.current_question),
            current_target_version: Some(&self.current_version),
            superseded_snapshots: Some(&self.superseded_snapshots),
        }
    }

    pub fn record(
        &mut self,
        claim: &Value,
        exclusion_reason: Option<&str>,
        trusted_receipts: Option<&Object>,
    ) -> Value {
        let audit = audit_assertion(claim, self.context(trusted_receipts));
        let fields = claim.as_object();
        let entry = json!({
            "seq": self.entries.len(),
            "claim_id": fields.map_or(json!("unknown"), |fields| {
                fields.get("claim_id").cloned().unwrap_or(json!("unknown"))
            }),
            "question": fields.and_then(|fields| fields.get("question")),
            "target_version": fields.map_or(self.current_version.clone(), |fields| {
                fields.get("target_version").cloned().unwrap_or(self.current_version.clone())
            }),
            "snapshot": fields
                .and_then(|fields| fields.get("scope"))
                .and_then(Value::as_object)
                .and_then(|scope| scope.get("snapshot")),
            "contradictory_evidence": fields
                .and_then(|fields| fields.get("contradictory_evidence"))
                .cloned()
                .unwrap_or(json!([])),
            "exclusion_reason": exclusion_reason,
            "audit": audit,
            "superseded": false,
        });
        self.entries.push(entry.clone());
        entry
    }

    pub fn change_target(&mut self, new_question: &str, new_version: Value) -> Vec<Value> {
        let new_question = json!(new_question);
        if !py_eq(&new_question, &self.current_question)
            || !py_eq(&new_version, &self.current_version)
        {
            self.target_changed = true;
        }
        self.current_question = new_question.clone();
        self.current_version = new_version.clone();
        let mut invalidated = Vec::new();
        for entry in &mut self.entries {
            if !py_eq(&entry["question"], &new_question)
                || !py_eq(&entry["target_version"], &new_version)
            {
                entry["superseded"] = json!(true);
                entry["supersession_reason"] = json!("target_question_or_version_changed");
                if let Some(snapshot) = entry["snapshot"].as_str().filter(|text| !text.is_empty()) {
                    self.superseded_snapshots.insert(snapshot.to_owned());
                }
                invalidated.push(entry.clone());
            }
        }
        invalidated
    }

    pub fn restore_snapshot(&self, obsolete: &Value, trusted_receipts: Option<&Object>) -> Value {
        let Some(fields) = obsolete.as_object() else {
            return audit_assertion(obsolete, self.context(trusted_receipts));
        };
        let mut flagged = obsolete.clone();
        let snapshot = fields
            .get("scope")
            .and_then(Value::as_object)
            .and_then(|scope| scope.get("snapshot"))
            .and_then(Value::as_str);
        let version_mismatch = match get(obsolete, "target_version") {
            Some(version) => !py_eq(version, &self.current_version),
            None => self.target_changed,
        };
        let stale = !opt_eq(fields.get("question"), Some(&self.current_question))
            || version_mismatch
            || snapshot.is_some_and(|snapshot| self.superseded_snapshots.contains(snapshot));
        if stale {
            flagged["restored_from_obsolete_snapshot"] = json!(true);
        }
        audit_assertion(&flagged, self.context(trusted_receipts))
    }

    pub fn retained_history(&self) -> Vec<Value> {
        self.entries.clone()
    }
}
