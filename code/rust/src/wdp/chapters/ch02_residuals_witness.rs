//! Chapter 2: typed witness tokens. Seven roles; a token's digest is SHA-256 over the
//! canonical JSON of {role, tag, payload}; changing role requires a declared adapter
//! hypothesis `ADAPTER_<FROM>_TO_<TO>`.
//!
//! Port of `ch02_residuals_witness.py` (reconstructed from the Python). Digests equal
//! the Python digests for JSON-representable payloads. The adapter check is a string
//! membership test on the declared hypotheses; it does not validate the hypothesis.
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use super::{report, ChapterReport};
use crate::wdp::core_types::{mismatch, Outcome, RefusalCode, Refused, Value};
use crate::wdp::digest::payload_digest;

/// The seven witness roles.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum WitnessRole {
    Registration,
    Distinction,
    Residual,
    Observation,
    Evaluation,
    Reaccess,
    Receipt,
}

impl WitnessRole {
    pub const ALL: [WitnessRole; 7] = [
        WitnessRole::Registration,
        WitnessRole::Distinction,
        WitnessRole::Residual,
        WitnessRole::Observation,
        WitnessRole::Evaluation,
        WitnessRole::Reaccess,
        WitnessRole::Receipt,
    ];

    /// The Python enum value, e.g. "Observation".
    pub fn value(&self) -> &'static str {
        match self {
            WitnessRole::Registration => "Registration",
            WitnessRole::Distinction => "Distinction",
            WitnessRole::Residual => "Residual",
            WitnessRole::Observation => "Observation",
            WitnessRole::Evaluation => "Evaluation",
            WitnessRole::Reaccess => "Reaccess",
            WitnessRole::Receipt => "Receipt",
        }
    }

    /// The Python enum name, e.g. "OBSERVATION".
    pub fn name(&self) -> &'static str {
        match self {
            WitnessRole::Registration => "REGISTRATION",
            WitnessRole::Distinction => "DISTINCTION",
            WitnessRole::Residual => "RESIDUAL",
            WitnessRole::Observation => "OBSERVATION",
            WitnessRole::Evaluation => "EVALUATION",
            WitnessRole::Reaccess => "REACCESS",
            WitnessRole::Receipt => "RECEIPT",
        }
    }
}

/// A witness token bound to one role.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypedWitnessToken {
    pub role: WitnessRole,
    pub tag: String,
    pub payload: BTreeMap<String, Value>,
    pub digest: String,
}

/// SHA-256 over the canonical JSON of {"role", "tag", "payload"}.
pub fn compute_payload_digest(
    role: WitnessRole,
    tag: &str,
    payload: &BTreeMap<String, Value>,
) -> Outcome<String> {
    let body = Value::map([
        ("role", Value::from(role.value())),
        ("tag", Value::from(tag)),
        ("payload", Value::Map(payload.clone())),
    ]);
    payload_digest(&body)
}

pub fn create_typed_witness(
    role: WitnessRole,
    tag: &str,
    payload: BTreeMap<String, Value>,
) -> Outcome<TypedWitnessToken> {
    let digest = compute_payload_digest(role, tag, &payload)?;
    Ok(TypedWitnessToken {
        role,
        tag: tag.to_owned(),
        payload,
        digest,
    })
}

/// Same role: returns the token. Otherwise refuses `SCOPE_VIOLATION` unless
/// `ADAPTER_<FROM>_TO_<TO>` is declared, and then re-digests the payload with
/// `_adapted_from` and `_adapter_hypothesis` added.
pub fn adapt_witness_role(
    token: &TypedWitnessToken,
    target_role: WitnessRole,
    declared_hypotheses: &[&str],
) -> Outcome<TypedWitnessToken> {
    if token.role == target_role {
        return Ok(token.clone());
    }
    let required = format!("ADAPTER_{}_TO_{}", token.role.name(), target_role.name());
    if !declared_hypotheses.iter().any(|h| *h == required) {
        return Err(Refused::new(
            RefusalCode::ScopeViolation,
            format!(
                "Cross-role coercion from {} to {} requires hypothesis {required}",
                token.role.value(),
                target_role.value()
            ),
        ));
    }
    let mut payload = token.payload.clone();
    payload.insert("_adapted_from".to_owned(), Value::from(token.role.value()));
    payload.insert("_adapter_hypothesis".to_owned(), Value::from(required));
    let digest = compute_payload_digest(target_role, &token.tag, &payload)?;
    Ok(TypedWitnessToken {
        role: target_role,
        tag: token.tag.clone(),
        payload,
        digest,
    })
}

/// Creates an Observation token, checks that coercion to Evaluation is refused
/// without the adapter and accepted with it.
pub fn evaluate_ch02() -> Outcome<ChapterReport> {
    let payload: BTreeMap<String, Value> = [
        ("sensor".to_owned(), Value::from("detector_1")),
        ("count".to_owned(), Value::from(42i64)),
    ]
    .into_iter()
    .collect();
    let token = create_typed_witness(WitnessRole::Observation, "obs_001", payload)?;
    match adapt_witness_role(&token, WitnessRole::Evaluation, &[]) {
        Err(r) if r.code == RefusalCode::ScopeViolation => {}
        _ => return Err(mismatch("Unlawful witness role coercion did not fail closed")),
    }
    adapt_witness_role(
        &token,
        WitnessRole::Evaluation,
        &["ADAPTER_OBSERVATION_TO_EVALUATION"],
    )
    .map_err(|r| Refused::new(r.code, "Lawful adapter coercion failed"))?;
    Ok(report([
        ("chapter", Value::from(2i64)),
        ("witness_role_isolation_verified", Value::from(true)),
        ("unlawful_coercions_refused", Value::from(true)),
        ("lawful_adapter_accepted", Value::from(true)),
        ("token_digest", Value::from(token.digest)),
    ]))
}
