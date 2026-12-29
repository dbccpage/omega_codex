//! The pilot operation: priced observation cost (P4, Codex GEN-WDP-47,
//! WDP section 14.6), with its input contract IC-1 to IC-9 (CTX-04).
//!
//! The command is built only from an admitted tree. It calls the same
//! `wdp::observation_cost::{solve, verify_certificate_json}` as the host
//! actions `wdp_observation_cost_solve` and `_verify`, so there is one
//! implementation. A proved infeasibility (an unresolved pair no instrument
//! separates) is a definite answer, `Resolved` with its witness pair.
//!
//! What the seam claims: it runs the existing solver and checker on admitted
//! input. Whether the numbers are right rests on the solver, its replay
//! checker and, after M2, the proof and correspondence evidence.
//! AuthorityEffect: None.

use r#type::context_outcome::ContextOutcome;
use r#type::exact_domain::{DomainError, INSTRUMENT_COST};
use wdp::observation_cost::{
    certificate_json, parse_canonical_rational, solve, verify_certificate_json, Instrument,
    ObservationCostError, ObservationInstance, MAX_INSTRUMENTS, MAX_PRICE_BITS, MAX_STATES,
};
use serde_json::{json, Value};

use super::admission::{exact_fields, object, to_value, Envelope, CANON_PY_SORTKEYS};
use super::limits::AcceptedLimits;
use super::refusal::{ContextRefusal, RefusalCode};
use super::registry::{
    Budget, ContextOperation, Effects, Idempotency, OperationDeclaration, OperationId,
};
use crate::jcs::Jcs;

/// Key order of `instance_sha256` (IC-8): Python `sort_keys`, code points.
pub const INSTANCE_CANON: &str = CANON_PY_SORTKEYS;

const INSTANCE_KEYS: [&str; 4] = ["states", "visible", "query", "instruments"];
const INSTRUMENT_KEYS: [&str; 3] = ["name", "outcomes", "cost"];

const BUDGET: Budget = Budget {
    max_states: MAX_STATES,
    max_instruments: MAX_INSTRUMENTS,
    max_price_bits: MAX_PRICE_BITS,
};
const CODEX_CLAIMS: &[&str] = &["GEN-WDP-47"];
const EVIDENCE_SLOTS: &[&str] = &["codex_pin", "contract", "lean", "correspondence", "replay"];

/// Exact declared work (CTX-03): `2^m` fixed-suite rows plus `2^n` adaptive
/// rows, which `solve` builds and `verify_certificate_json` replays.
pub fn declared_work_units(states: usize, instruments: usize) -> u64 {
    (1u64 << instruments) + (1u64 << states)
}

fn labels(tree: &Jcs, scope: &str) -> Result<Vec<String>, ContextRefusal> {
    let Jcs::Array(items) = tree else {
        return Err(ContextRefusal::new(RefusalCode::WrongType, scope));
    };
    items
        .iter()
        .enumerate()
        .map(|(i, item)| match item {
            // IC-2: labels are compared by code point after JSON unescape, with
            // no Unicode normalization.
            Jcs::String(s) => Ok(s.clone()),
            _ => Err(ContextRefusal::new(
                RefusalCode::WrongType,
                format!("{scope}[{i}]"),
            )),
        })
        .collect()
}

fn refusal_for(error: ObservationCostError) -> ContextRefusal {
    let (code, scope) = match error {
        ObservationCostError::CapExceeded => (
            RefusalCode::CapExceeded,
            format!("at most {MAX_STATES} states and {MAX_INSTRUMENTS} instruments"),
        ),
        ObservationCostError::Misaligned => (RefusalCode::Misaligned, "instance".to_owned()),
        ObservationCostError::DuplicateState => {
            (RefusalCode::DuplicateState, "instance.states".to_owned())
        }
        ObservationCostError::BadInstrumentName => (
            RefusalCode::BadInstrumentName,
            "instance.instruments".to_owned(),
        ),
        ObservationCostError::BadPrice => (
            RefusalCode::BadPrice,
            format!("positive, within {MAX_PRICE_BITS} bits"),
        ),
    };
    ContextRefusal::new(code, scope)
}

fn instrument(tree: &Jcs, scope: &str) -> Result<Instrument, ContextRefusal> {
    let f = exact_fields(
        object(tree, scope)?,
        &INSTRUMENT_KEYS,
        &[],
        &format!("{scope}."),
    )?;
    let name = match f[0] {
        Some(Jcs::String(s)) => s.clone(),
        _ => {
            return Err(ContextRefusal::new(
                RefusalCode::WrongType,
                format!("{scope}.name"),
            ))
        }
    };
    let outcomes = labels(f[1].unwrap_or(&Jcs::Null), &format!("{scope}.outcomes"))?;
    // IC-3: canonical positive rational text only; a JSON number, sign,
    // decimal, exponent or non-reduced fraction is refused.
    let text = match f[2] {
        Some(Jcs::String(text)) => text.as_str(),
        _ => "",
    };
    let cost = parse_canonical_rational(text).map_err(|_| {
        ContextRefusal::new(RefusalCode::PriceNotRationalText, format!("{scope}.cost"))
    })?;
    // IC-3a: an input cost's denominator must lie in the declared
    // instrument-cost admission domain; a float-shaped or over-long
    // denominator is refused, never rounded. This is an input policy on the
    // value's shape, not evidence of where it came from, and it is never
    // applied to an exact result (the domain is not closed under addition).
    INSTRUMENT_COST.check_text(text).map_err(|e| {
        let code = match e {
            DomainError::FloatShaped { .. } => RefusalCode::PriceFloatShaped,
            DomainError::OutOfDomain { .. } => RefusalCode::PriceDenominatorOutOfDomain,
            DomainError::ZeroDenominator { .. } | DomainError::NotCanonical { .. } => RefusalCode::PriceNotRationalText,
        };
        ContextRefusal::new(code, format!("{scope}.cost"))
    })?;
    Ok(Instrument {
        name,
        outcomes,
        cost,
    })
}

/// IC-1, IC-4, IC-5: exactly the four fields; caps refuse, never truncate;
/// the pairs to separate are derived from `visible` and `query`, so the
/// legacy `pairs_to_separate` form is an unknown field.
fn instance(tree: &Jcs) -> Result<ObservationInstance, ContextRefusal> {
    let f = exact_fields(object(tree, "instance")?, &INSTANCE_KEYS, &[], "instance.")?;
    let states = labels(f[0].unwrap_or(&Jcs::Null), "instance.states")?;
    let visible = labels(f[1].unwrap_or(&Jcs::Null), "instance.visible")?;
    let query = labels(f[2].unwrap_or(&Jcs::Null), "instance.query")?;
    let Some(Jcs::Array(items)) = f[3] else {
        return Err(ContextRefusal::new(
            RefusalCode::WrongType,
            "instance.instruments",
        ));
    };
    if states.len() > MAX_STATES || items.len() > MAX_INSTRUMENTS {
        return Err(refusal_for(ObservationCostError::CapExceeded));
    }
    let instruments = items
        .iter()
        .enumerate()
        .map(|(i, item)| instrument(item, &format!("instance.instruments[{i}]")))
        .collect::<Result<Vec<_>, _>>()?;
    ObservationInstance::new(states, visible, query, instruments).map_err(refusal_for)
}

fn declaration(id: OperationId) -> OperationDeclaration {
    OperationDeclaration {
        id,
        owner: "wdp::observation_cost",
        effects: Effects::None,
        budget: BUDGET,
        idempotency: Idempotency::PureByInputDigest,
        codex_claims: CODEX_CLAIMS,
        evidence_slots: EVIDENCE_SLOTS,
    }
}

/// `POST /v1/context/observation-cost/solve`.
pub struct ObservationCostSolve;

impl ContextOperation for ObservationCostSolve {
    type Command = ObservationInstance;
    type Output = Value;

    fn declaration() -> OperationDeclaration {
        declaration(OperationId::ObservationCostSolve)
    }

    fn command(envelope: &Envelope<'_>) -> Result<Self::Command, ContextRefusal> {
        instance(envelope.instance)
    }

    fn work_units(command: &Self::Command) -> u64 {
        declared_work_units(command.states().len(), command.instruments().len())
    }

    fn instance_sha256(command: &Self::Command) -> Option<String> {
        Some(command.instance_sha256())
    }

    fn execute(command: &Self::Command, _limits: &AcceptedLimits) -> ContextOutcome<Value> {
        let certificate = solve(command);
        let json = certificate_json(&certificate);
        // IC-9: costs are canonical rational text; an infeasible value is null
        // and the witness pair names two states no instrument separates.
        let result = match certificate.infeasible_pair {
            Some((x, y)) => json!({
                "status": "infeasible",
                "witness_pair": [command.states()[x], command.states()[y]],
                "certificate": json,
            }),
            None => json!({
                "status": "feasible",
                "fixed_value": json["fixed"]["value"],
                "adaptive_value": json["adaptive"]["value"],
                "certificate": json,
            }),
        };
        ContextOutcome::Resolved { result }
    }
}

/// `POST /v1/context/observation-cost/verify`.
pub struct ObservationCostVerify;

/// A verify command: the instance and the certificate to replay against it.
pub struct VerifyCommand {
    instance: ObservationInstance,
    certificate: Value,
}

impl ContextOperation for ObservationCostVerify {
    type Command = VerifyCommand;
    type Output = Value;

    fn declaration() -> OperationDeclaration {
        declaration(OperationId::ObservationCostVerify)
    }

    fn command(envelope: &Envelope<'_>) -> Result<Self::Command, ContextRefusal> {
        let certificate = envelope
            .certificate
            .ok_or_else(|| ContextRefusal::new(RefusalCode::MissingField, "certificate"))?;
        Ok(VerifyCommand {
            instance: instance(envelope.instance)?,
            certificate: to_value(certificate),
        })
    }

    fn work_units(command: &Self::Command) -> u64 {
        declared_work_units(
            command.instance.states().len(),
            command.instance.instruments().len(),
        )
    }

    fn instance_sha256(command: &Self::Command) -> Option<String> {
        Some(command.instance.instance_sha256())
    }

    fn execute(command: &Self::Command, _limits: &AcceptedLimits) -> ContextOutcome<Value> {
        // A rejected certificate is a definite answer about that certificate.
        let verdict = verify_certificate_json(&command.instance, &command.certificate);
        ContextOutcome::Resolved {
            result: json!({
                "status": if verdict.accepted { "verified" } else { "rejected" },
                "code": verdict.code,
                "detail": verdict.detail,
            }),
        }
    }
}
