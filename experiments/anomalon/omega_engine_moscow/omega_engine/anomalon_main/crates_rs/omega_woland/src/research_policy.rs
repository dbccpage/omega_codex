//! Research repair policy for the Woland paper run graph.
//!
//! AuthorityEffect: None. Ported from the Python
//! `omega_engine_woland.domain.services.paper_run`, `domain.research.claim_ir`
//! and `domain.research.authorization` modules: claim classification,
//! obligation derivation, stage planning, fail-closed transition validation and
//! the deny-only authorization receipt check. The receipt check refuses; it
//! never accepts. ACCEPT stays fenced, and an agent or sentinel operator is
//! refused, so no model output can authorize anything through this module.

use crate::residual_licensing::DomainRefusal;
use omega_types::python_unicode::{lowercase, repr_string, uppercase};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeSet;

/// The paper stage pipeline ids in pipeline order.
pub const PAPER_STAGE_ORDER: [&str; 7] = [
    "stage_0_redteam",
    "stage_1_improver",
    "stage_2_adversary",
    "stage_3_proof_signoff",
    "stage_4_release_preflight",
    "stage_5_build_public_object",
    "stage_omega_omc",
];

const ROLE_EVENTS: [(&str, [&str; 4]); 4] = [
    (
        "proposer",
        [
            "candidate_patch",
            "new_obligation",
            "proof_attempt",
            "countermodel_candidate",
        ],
    ),
    (
        "evaluator",
        [
            "finding",
            "measurement",
            "local_gate_disposition",
            "evaluation_receipt",
        ],
    ),
    (
        "witness",
        [
            "correspondence_admitted",
            "correspondence_refused",
            "witness_receipt",
            "",
        ],
    ),
    (
        "authorizer",
        [
            "human_accept",
            "human_reject",
            "human_hold",
            "promotion_decision",
        ],
    ),
];

const GLOBAL_FORBIDDEN: [&str; 4] = [
    "global_green",
    "authority_mint",
    "self_authorize",
    "fabricate_evidence",
];

const AGENT_SENTINELS: [&str; 6] = ["agent", "auto", "automatic", "bot", "system", "oears-host"];

const LOCUS: &str = "TransitionValidatorService";

/// Python `str.strip()`: Unicode whitespace plus the separators U+001C..U+001F.
fn py_strip(text: &str) -> &str {
    text.trim_matches(|c: char| c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c))
}

/// `ObligationPolicyService.kind_from_mechanization_class`.
pub fn kind_from_mechanization_class(mechanization_class: &str) -> &'static str {
    let m = uppercase(mechanization_class);
    let has = |needle: &str| m.contains(needle);
    if has("LEAN") && !has("TOY") {
        "mechanization"
    } else if has("LEAN_TOY") || has("TOY") {
        "theorem"
    } else if has("PYTHON") || has("NUMERICAL") || has("INSTANCE") || has("EXACT") {
        "computational"
    } else if has("SCOPE") || has("FENCE") || has("NONCLAIM") {
        "scope_fence"
    } else if has("PROSE") {
        "theorem"
    } else if has("CITATION") || has("LITERATURE") {
        "literature"
    } else {
        "unknown"
    }
}

/// `ClaimIRItem.to_claim_node`: the kind and the claim ceiling of one claim.
pub fn classify_claim(mechanization_class: &str) -> (&'static str, &'static str) {
    let kind = kind_from_mechanization_class(mechanization_class);
    let m = uppercase(mechanization_class);
    let ceiling = if m.contains("LEAN") && !m.contains("TOY") {
        "MECHANIZED_CORE_ONLY"
    } else if kind == "scope_fence" {
        "SCOPE_FENCE"
    } else {
        "DECLARED"
    };
    (kind, ceiling)
}

/// `ObligationPolicyService.obligations_for_kind`.
pub fn obligations_for_kind(kind: &str) -> &'static [&'static str] {
    match lowercase(kind).as_str() {
        "theorem" => &["prose_proof", "countermodel"],
        "mechanization" => &["lean_kernel", "prose_lean_binding", "prose_proof"],
        "computational" => &["code_test", "replay"],
        "empirical" => &["replay", "citation"],
        "literature" => &["citation"],
        "release" => &["package_build", "hash_audit"],
        "scope_fence" => &["nonclaim_fence"],
        _ => &["prose_consistency"],
    }
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClaimWire {
    pub claim_id: String,
    pub kind: String,
    pub mechanization_class: String,
    pub lean_na_reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ObligationRow {
    pub obligation_id: String,
    pub claim_id: String,
    pub kind: &'static str,
    pub disposition: &'static str,
}

/// `ObligationPolicyService.derive_obligations`, in claim then policy order.
pub fn derive_obligations(claims: &[ClaimWire]) -> Vec<ObligationRow> {
    let mut rows = Vec::new();
    for claim in claims {
        let toy = uppercase(&claim.mechanization_class).contains("TOY");
        for &kind in obligations_for_kind(&claim.kind) {
            let lean = matches!(kind, "lean_kernel" | "prose_lean_binding");
            let not_applicable = lean && (!claim.lean_na_reason.is_empty() || toy);
            rows.push(ObligationRow {
                obligation_id: format!("{}:{kind}", claim.claim_id),
                claim_id: claim.claim_id.clone(),
                kind,
                disposition: if not_applicable {
                    "not_applicable"
                } else {
                    "unchecked"
                },
            });
        }
    }
    rows
}

/// `StagePipelinePlanningService.stages_for_obligations`, in pipeline order.
pub fn stages_for_obligations<'a>(kinds: impl IntoIterator<Item = &'a str>) -> Vec<&'static str> {
    let kinds: BTreeSet<&str> = kinds.into_iter().collect();
    let any = |names: &[&str]| names.iter().any(|name| kinds.contains(name));
    let mut needed: BTreeSet<&'static str> = [
        "stage_0_redteam",
        "stage_4_release_preflight",
        "stage_omega_omc",
    ]
    .into();
    if any(&[
        "prose_proof",
        "prose_consistency",
        "countermodel",
        "nonclaim_fence",
        "citation",
    ]) {
        needed.extend(["stage_1_improver", "stage_2_adversary"]);
    }
    if any(&["lean_kernel", "prose_lean_binding"]) {
        needed.insert("stage_3_proof_signoff");
    }
    if any(&[
        "code_test",
        "mutation",
        "replay",
        "package_build",
        "hash_audit",
    ]) {
        needed.extend(["stage_4_release_preflight", "stage_5_build_public_object"]);
    }
    PAPER_STAGE_ORDER
        .into_iter()
        .filter(|stage| needed.contains(stage))
        .collect()
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ObligationWire {
    pub kind: String,
    pub disposition: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StagePlan {
    pub required: Vec<&'static str>,
    pub skipped: Vec<&'static str>,
    pub notes: Vec<&'static str>,
}

/// `StagePipelinePlanningService.recompute_stages`.
pub fn recompute_stages(obligations: &[ObligationWire], dev_only: bool) -> StagePlan {
    let active = obligations
        .iter()
        .filter(|o| o.disposition != "not_applicable")
        .map(|o| o.kind.as_str());
    let mut required = stages_for_obligations(active);
    let mut notes = Vec::new();
    if dev_only {
        required.retain(|s| !matches!(*s, "stage_5_build_public_object" | "stage_omega_omc"));
        notes.push(
            "dev-only mode active: skipping paper-build (stage 5) and OMC red team (stage Ω).",
        );
    }
    let skipped = PAPER_STAGE_ORDER
        .into_iter()
        .filter(|s| !required.contains(s))
        .collect();
    StagePlan {
        required,
        skipped,
        notes,
    }
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TransitionWire {
    pub role: String,
    pub event_type: String,
    pub carrier_hash: String,
    pub post_build: bool,
    pub source_mutated_after_build: bool,
    pub claims_pass: bool,
    pub authority_effect: String,
}

fn refuse(code: &str, message: String) -> Result<(), DomainRefusal> {
    Err(DomainRefusal::new(code, message))
}

fn allowed_events(role: &str) -> Option<Vec<&'static str>> {
    ROLE_EVENTS
        .iter()
        .find(|(name, _)| *name == role)
        .map(|(_, events)| {
            let mut sorted: Vec<&'static str> =
                events.iter().copied().filter(|e| !e.is_empty()).collect();
            sorted.sort_unstable();
            sorted
        })
}

/// `TransitionValidatorService.validate_transition`: the first failing rule wins.
pub fn validate_transition(ev: &TransitionWire) -> Result<(), DomainRefusal> {
    let ae = if ev.authority_effect.is_empty() {
        "None"
    } else {
        ev.authority_effect.as_str()
    };
    if ae != "None" {
        let message = format!(
            "illegal authority_effect {}; machine ceiling is None",
            repr_string(ae)
        );
        return refuse("ILLEGAL_AUTHORITY_EFFECT", message);
    }
    let et = py_strip(&ev.event_type);
    if et.is_empty() {
        return refuse("EVENT_TYPE_REQUIRED", "event_type required".into());
    }
    if GLOBAL_FORBIDDEN.contains(&lowercase(et).as_str()) || GLOBAL_FORBIDDEN.contains(&et) {
        return refuse(
            "GLOBALLY_FORBIDDEN_EVENT",
            format!("globally forbidden event: {et}"),
        );
    }
    let role = lowercase(&ev.role);
    let Some(allowed) = allowed_events(&role) else {
        return refuse(
            "UNKNOWN_ROLE",
            format!("unknown role {}", repr_string(&role)),
        );
    };
    if ev.post_build && ev.source_mutated_after_build {
        let message = "post-build source mutation without rebuild/new digest is refused";
        return refuse("POST_BUILD_MUTATION_REFUSED", message.into());
    }
    let pass_event = matches!(et, "evaluation_pass" | "PASS" | "evaluator_pass");
    if role == "proposer" && (ev.claims_pass || pass_event) {
        return refuse(
            "PROPOSER_PASS_REFUSED",
            "proposer cannot emit evaluator PASS".into(),
        );
    }
    if role == "evaluator" && matches!(et, "candidate_patch" | "source_edit" | "claim_promotion") {
        let message = "evaluator cannot mutate candidate or promote claims";
        return refuse("EVALUATOR_MUTATION_REFUSED", message.into());
    }
    if matches!(et, "promotion_decision" | "human_accept") && role != "authorizer" {
        let message = "only authorizer (human/host) may promote or ACCEPT";
        return refuse("UNAUTHORIZED_PROMOTION", message.into());
    }
    if role == "witness" && matches!(et, "candidate_patch" | "source_edit") {
        let message = "witness cannot produce candidate patches";
        return refuse("WITNESS_MUTATION_REFUSED", message.into());
    }
    if !allowed.contains(&et) {
        let listed: Vec<String> = allowed.iter().map(|e| repr_string(e)).collect();
        let message = format!(
            "role {role} may not emit event {}; allowed=[{}]",
            repr_string(et),
            listed.join(", ")
        );
        return refuse("ROLE_EVENT_NOT_ALLOWED", message);
    }
    if py_strip(&ev.carrier_hash).is_empty() {
        let message = "carrier_hash required on every transition";
        return refuse("CARRIER_HASH_REQUIRED", message.into());
    }
    Ok(())
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AuthorizationWire {
    pub authority_effect: String,
    pub claims_global_green: bool,
    pub decision: String,
    pub operator_id: String,
    pub proposal_hash: String,
    pub pre_tree_hash: String,
    pub result_token: String,
}

/// `AuthorizationReceipt.__post_init__`: refuse, or answer the result token.
///
/// Deny-only: ACCEPT is refused until an external decision validator exists.
pub fn check_authorization(receipt: &AuthorizationWire) -> Result<String, DomainRefusal> {
    let fail = |code: &str, message: String| Err(DomainRefusal::new(code, message));
    if receipt.authority_effect != "None" {
        return fail(
            "AUTHORIZATION_AUTHORITY_EFFECT",
            "authority_effect must be None".into(),
        );
    }
    if receipt.claims_global_green {
        return fail(
            "AUTHORIZATION_GLOBAL_GREEN",
            "authorization must not claim GlobalGreen".into(),
        );
    }
    let decision = receipt.decision.as_str();
    if !matches!(decision, "ACCEPT" | "REJECT" | "HOLD") {
        return fail(
            "AUTHORIZATION_DECISION",
            format!("bad decision {}", repr_string(decision)),
        );
    }
    if decision == "ACCEPT" {
        let message = "ACCEPT is fenced until the external decision validator P3-07D";
        return fail("AUTHORIZATION_ACCEPT_FENCED", message.into());
    }
    let operator = py_strip(&receipt.operator_id);
    if operator.is_empty() {
        return fail(
            "AUTHORIZATION_OPERATOR_REQUIRED",
            "operator_id required".into(),
        );
    }
    if AGENT_SENTINELS.contains(&lowercase(operator).as_str()) {
        return fail(
            "AUTHORIZATION_AGENT_OPERATOR",
            "agent/sentinel operator_id refused".into(),
        );
    }
    if receipt.proposal_hash.chars().count() != 64 {
        return fail(
            "AUTHORIZATION_HASH_LENGTH",
            "proposal_hash must be 64-char hex".into(),
        );
    }
    if receipt.pre_tree_hash.chars().count() != 64 {
        return fail(
            "AUTHORIZATION_HASH_LENGTH",
            "pre_tree_hash must be 64-char hex".into(),
        );
    }
    if !receipt.result_token.is_empty() {
        return Ok(receipt.result_token.clone());
    }
    Ok(if decision == "REJECT" {
        "HUMAN_PROMOTION_REFUSED"
    } else {
        "AWAITING_HUMAN_PROMOTION"
    }
    .to_owned())
}

fn decode<T: for<'de> Deserialize<'de>>(payload: &Value, key: &str) -> Result<T, DomainRefusal> {
    serde_json::from_value(payload.get(key).cloned().unwrap_or(Value::Null)).map_err(|error| {
        DomainRefusal::new("WOLAND_DOMAIN_INPUT_INVALID", format!("{key}: {error}"))
    })
}

fn refusal_value(result: Result<(), DomainRefusal>) -> Value {
    match result {
        Ok(()) => Value::Null,
        Err(refusal) => json!({"code": refusal.code, "message": refusal.message, "locus": LOCUS}),
    }
}

/// Operations of this module, keyed by name; `None` for an unknown name.
pub fn dispatch(operation: &str, payload: &Value) -> Option<Result<Value, DomainRefusal>> {
    let answer = match operation {
        "paper_stage_order" => Ok(json!(PAPER_STAGE_ORDER)),
        "claims_classify" => decode::<Vec<String>>(payload, "mechanization_classes").map(|items| {
            let rows: Vec<Value> = items
                .iter()
                .map(|m| {
                    let (kind, ceiling) = classify_claim(m);
                    json!({"kind": kind, "claim_ceiling": ceiling})
                })
                .collect();
            json!(rows)
        }),
        "obligations_derive" => decode::<Vec<ClaimWire>>(payload, "claims")
            .map(|claims| json!(derive_obligations(&claims))),
        "stages_for_obligations" => decode::<Vec<String>>(payload, "kinds")
            .map(|kinds| json!(stages_for_obligations(kinds.iter().map(String::as_str)))),
        "stages_recompute" => (|| {
            let obligations: Vec<ObligationWire> = decode(payload, "obligations")?;
            let dev_only: bool = decode(payload, "dev_only")?;
            Ok(json!(recompute_stages(&obligations, dev_only)))
        })(),
        "transition_validate" => decode::<TransitionWire>(payload, "event")
            .map(|event| json!({"refusal": refusal_value(validate_transition(&event))})),
        "authorization_check" => decode::<AuthorizationWire>(payload, "receipt").map(|receipt| {
            match check_authorization(&receipt) {
                Ok(token) => json!({"result_token": token, "refusal": null}),
                Err(r) => {
                    json!({"result_token": null, "refusal": {"code": r.code, "message": r.message}})
                }
            }
        }),
        _ => return None,
    };
    Some(answer)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn event(role: &str, event_type: &str) -> TransitionWire {
        TransitionWire {
            role: role.into(),
            event_type: event_type.into(),
            carrier_hash: "abc".into(),
            post_build: false,
            source_mutated_after_build: false,
            claims_pass: false,
            authority_effect: "None".into(),
        }
    }

    fn code(ev: &TransitionWire) -> Option<String> {
        validate_transition(ev).err().map(|r| r.code)
    }

    #[test]
    fn mechanization_classes_map_to_kinds_and_ceilings() {
        assert_eq!(
            classify_claim("LEAN_FULL"),
            ("mechanization", "MECHANIZED_CORE_ONLY")
        );
        assert_eq!(classify_claim("lean_toy"), ("theorem", "DECLARED"));
        assert_eq!(
            classify_claim("SCOPE_FENCE"),
            ("scope_fence", "SCOPE_FENCE")
        );
        assert_eq!(
            classify_claim("python exact"),
            ("computational", "DECLARED")
        );
        assert_eq!(classify_claim(""), ("unknown", "DECLARED"));
    }

    #[test]
    fn lean_obligations_are_not_applicable_for_toys_and_reasons() {
        let claims = [ClaimWire {
            claim_id: "C".into(),
            kind: "Mechanization".into(),
            mechanization_class: "LEAN".into(),
            lean_na_reason: "no kernel".into(),
        }];
        let rows = derive_obligations(&claims);
        let dispositions: Vec<_> = rows.iter().map(|r| (r.kind, r.disposition)).collect();
        assert_eq!(
            dispositions,
            vec![
                ("lean_kernel", "not_applicable"),
                ("prose_lean_binding", "not_applicable"),
                ("prose_proof", "unchecked"),
            ]
        );
        assert_eq!(rows[0].obligation_id, "C:lean_kernel");
    }

    #[test]
    fn stages_follow_the_pipeline_order() {
        assert_eq!(
            stages_for_obligations(["lean_kernel", "code_test"]),
            vec![
                "stage_0_redteam",
                "stage_3_proof_signoff",
                "stage_4_release_preflight",
                "stage_5_build_public_object",
                "stage_omega_omc",
            ]
        );
        let plan = recompute_stages(
            &[ObligationWire {
                kind: "citation".into(),
                disposition: "unchecked".into(),
            }],
            true,
        );
        assert_eq!(
            plan.required,
            vec![
                "stage_0_redteam",
                "stage_1_improver",
                "stage_2_adversary",
                "stage_4_release_preflight"
            ]
        );
        assert_eq!(plan.skipped.len(), 3);
        assert_eq!(plan.notes.len(), 1);
    }

    #[test]
    fn transitions_refuse_in_rule_order() {
        assert_eq!(code(&event("proposer", "candidate_patch")), None);
        let mut ev = event("proposer", "global_green");
        ev.authority_effect = "Root".into();
        assert_eq!(code(&ev).as_deref(), Some("ILLEGAL_AUTHORITY_EFFECT"));
        assert_eq!(
            code(&event("proposer", " ")).as_deref(),
            Some("EVENT_TYPE_REQUIRED")
        );
        assert_eq!(
            code(&event("ghost", "GLOBAL_GREEN")).as_deref(),
            Some("GLOBALLY_FORBIDDEN_EVENT")
        );
        assert_eq!(
            code(&event("ghost", "finding")).as_deref(),
            Some("UNKNOWN_ROLE")
        );
        assert_eq!(
            code(&event("proposer", "PASS")).as_deref(),
            Some("PROPOSER_PASS_REFUSED")
        );
        assert_eq!(
            code(&event("evaluator", "source_edit")).as_deref(),
            Some("EVALUATOR_MUTATION_REFUSED")
        );
        assert_eq!(
            code(&event("witness", "human_accept")).as_deref(),
            Some("UNAUTHORIZED_PROMOTION")
        );
        assert_eq!(
            code(&event("witness", "source_edit")).as_deref(),
            Some("WITNESS_MUTATION_REFUSED")
        );
        let mut blank = event("authorizer", "human_hold");
        blank.carrier_hash = "  ".into();
        assert_eq!(code(&blank).as_deref(), Some("CARRIER_HASH_REQUIRED"));
        let refused = validate_transition(&event("witness", "finding")).unwrap_err();
        assert_eq!(
            refused.message,
            "role witness may not emit event 'finding'; allowed=['correspondence_admitted', \
             'correspondence_refused', 'witness_receipt']"
        );
    }

    fn receipt(decision: &str, operator: &str) -> AuthorizationWire {
        AuthorizationWire {
            authority_effect: "None".into(),
            claims_global_green: false,
            decision: decision.into(),
            operator_id: operator.into(),
            proposal_hash: "a".repeat(64),
            pre_tree_hash: "b".repeat(64),
            result_token: String::new(),
        }
    }

    #[test]
    fn authorization_is_deny_only_and_refuses_agents() {
        assert_eq!(
            check_authorization(&receipt("HOLD", "alice")).unwrap(),
            "AWAITING_HUMAN_PROMOTION"
        );
        assert_eq!(
            check_authorization(&receipt("REJECT", "alice")).unwrap(),
            "HUMAN_PROMOTION_REFUSED"
        );
        let accept = check_authorization(&receipt("ACCEPT", "alice")).unwrap_err();
        assert_eq!(accept.code, "AUTHORIZATION_ACCEPT_FENCED");
        let agent = check_authorization(&receipt("HOLD", " Bot ")).unwrap_err();
        assert_eq!(agent.code, "AUTHORIZATION_AGENT_OPERATOR");
        let mut short = receipt("HOLD", "alice");
        short.pre_tree_hash = "c".into();
        assert_eq!(
            check_authorization(&short).unwrap_err().message,
            "pre_tree_hash must be 64-char hex"
        );
    }
}
