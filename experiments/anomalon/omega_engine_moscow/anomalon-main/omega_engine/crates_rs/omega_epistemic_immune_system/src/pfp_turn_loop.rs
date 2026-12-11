//! Legacy PFP immune turn loop, moved from Python. AuthorityEffect: None.
//!
//! This is the rule core of the Symbol Game copy of the immune turn loop
//! (`omega_engine_pfp.domain.bounded_contexts.governance.immune`): the MHC
//! window, the integer Hill quorum, kinetic proofreading, the legacy
//! two-signal danger gate and the bounded complement cascade. It is not the
//! OEEIS gate in [`crate::danger_gate`]: a HIGH or CRITICAL Signal 2 alone
//! still locks down here, and Signal 2 independence is not checked. The
//! Python behaviour was frozen in
//! `tests/omega_epistemic_immune_system/fixtures/pfp_immune_turn_loop_golden.json`
//! before the Python bodies were removed.
//!
//! One request carries an `operation`; the answer is the decided value or
//! `{"refusal": {"code", "message"}}`. All arithmetic is integer or exact
//! rational.

use crate::allostery::{canonical, rational};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;
use serde_json::{json, Map, Value};

/// Code of every input refusal of this module.
pub const INVALID_INPUT: &str = "IMMUNE_INVALID_INPUT";
/// Largest Hill coefficient accepted; Python had no bound.
pub const MAX_HILL_COEFFICIENT: u64 = 1024;

type Answer = Result<Value, String>;

fn get<'a>(obj: &'a Map<String, Value>, key: &str) -> Result<&'a Value, String> {
    obj.get(key).ok_or_else(|| format!("missing field {key}"))
}

fn int(obj: &Map<String, Value>, key: &str) -> Result<i64, String> {
    get(obj, key)?
        .as_i64()
        .ok_or_else(|| format!("{key} must be an integer"))
}

fn positive(obj: &Map<String, Value>, key: &str, message: &str) -> Result<i64, String> {
    match int(obj, key) {
        Ok(v) if v >= 1 => Ok(v),
        _ => Err(message.to_owned()),
    }
}

fn text<'a>(obj: &'a Map<String, Value>, key: &str) -> Result<&'a str, String> {
    get(obj, key)?
        .as_str()
        .ok_or_else(|| format!("{key} must be a string"))
}

fn object<'a>(value: &'a Value, key: &str) -> Result<&'a Map<String, Value>, String> {
    value
        .as_object()
        .ok_or_else(|| format!("{key} must be an object"))
}

/// Signal 2 as the legacy gate reads it.
struct Signal2 {
    danger_type: String,
    severity: String,
    defect_count: i64,
}

fn signal2(value: &Value) -> Result<Option<Signal2>, String> {
    if value.is_null() {
        return Ok(None);
    }
    let obj = object(value, "signal2")?;
    let severity = text(obj, "severity")?;
    if !matches!(severity, "LOW" | "MEDIUM" | "HIGH" | "CRITICAL") {
        return Err(format!("unknown severity {severity}"));
    }
    let defect_count = int(obj, "defect_count")?;
    if defect_count < 0 {
        return Err(format!(
            "defect_count must be non-negative int, got {defect_count}"
        ));
    }
    Ok(Some(Signal2 {
        danger_type: text(obj, "danger_type")?.to_owned(),
        severity: severity.to_owned(),
        defect_count,
    }))
}

fn severe(severity: &str) -> bool {
    matches!(severity, "HIGH" | "CRITICAL")
}

fn decision(
    decision: &str,
    is_refusal: bool,
    disposition: &str,
    signal1_count: usize,
    severity: Option<&str>,
    is_suppressed: bool,
    rationale: String,
) -> Value {
    json!({
        "decision": decision,
        "is_refusal": is_refusal,
        "disposition": disposition,
        "signal1_count": signal1_count,
        "signal2_severity": severity,
        "is_suppressed": is_suppressed,
        "rationale": rationale,
    })
}

/// The legacy four-way danger gate over a Signal 1 count and an optional Signal 2.
fn danger_gate(signal1_count: usize, s2: Option<&Signal2>) -> Value {
    let has1 = signal1_count > 0;
    let active2 = s2.filter(|s| s.defect_count > 0);
    match (has1, active2) {
        (false, None) => decision(
            "TOLERATED",
            false,
            "TOLERATED",
            0,
            None,
            false,
            "Clean execution: neither pathogen epitope nor structural damage detected.".to_owned(),
        ),
        (true, None) => decision(
            "DIAGNOSTIC_ONLY",
            false,
            "DIAGNOSTIC_ONLY",
            signal1_count,
            None,
            false,
            format!(
                "Signal 1 detected ({signal1_count} epitope match(es)), but zero structural damage \
                 (Signal 2 absent). Tolerated as benign probe or diagnostic context per Matzinger Danger Theory."
            ),
        ),
        (false, Some(s)) => {
            let critical = severe(&s.severity);
            decision(
                if critical { "DEFENSIVE_LOCKDOWN" } else { "DIAGNOSTIC_ONLY" },
                critical,
                if critical { "REFUSE" } else { "DIAGNOSTIC_ONLY" },
                0,
                Some(&s.severity),
                critical,
                format!(
                    "Signal 2 alarmin activated (type={}, severity={}) without prior known epitope match. \
                     Structural defect requires inspection.",
                    s.danger_type, s.severity
                ),
            )
        }
        (true, Some(s)) if severe(&s.severity) => decision(
            "QUARANTINED",
            true,
            "REFUSE",
            signal1_count,
            Some(&s.severity),
            true,
            format!(
                "Corroborated pathogen: {signal1_count} epitope match(es) co-occur with severe structural damage \
                 (type={}, severity={}). Quarantined.",
                s.danger_type, s.severity
            ),
        ),
        (true, Some(s)) => decision(
            "DEFENSIVE_LOCKDOWN",
            true,
            "REFUSE",
            signal1_count,
            Some(&s.severity),
            true,
            format!(
                "Corroborated low/medium breach: {signal1_count} match(es) with Signal 2 defect. \
                 Defensive lockdown engaged."
            ),
        ),
    }
}

struct Hill {
    n: u32,
    kd: BigInt,
    quiescent_ceiling: BigRational,
    active_floor: BigRational,
}

fn hill(obj: &Map<String, Value>) -> Result<Hill, String> {
    let n = positive(
        obj,
        "hill_coefficient",
        "hill_coefficient n must be integer >= 1",
    )?;
    if n as u64 > MAX_HILL_COEFFICIENT {
        return Err(format!(
            "hill_coefficient n must be <= {MAX_HILL_COEFFICIENT}"
        ));
    }
    let kd = positive(obj, "kd", "kd must be integer >= 1")?;
    let bound = |key: &str| rational(get(obj, key)?, key).map_err(|refusal| refusal.message);
    Ok(Hill {
        n: n as u32,
        kd: BigInt::from(kd),
        quiescent_ceiling: bound("quiescent_ceiling")?,
        active_floor: bound("active_floor")?,
    })
}

/// `H(theta) = theta^n / (Kd^n + theta^n)` and its three-way state.
fn allostery(h: &Hill, theta: i64) -> Result<(&'static str, BigRational), String> {
    if theta < 0 {
        return Err("theta must be a non-negative integer".to_owned());
    }
    let response = if theta == 0 {
        BigRational::zero()
    } else {
        let theta_n = BigInt::from(theta).pow(h.n);
        let kd_n = h.kd.pow(h.n);
        BigRational::new(theta_n.clone(), kd_n + theta_n)
    };
    let state = if response <= h.quiescent_ceiling {
        "QUIESCENT"
    } else if response >= h.active_floor {
        "ACTIVE"
    } else {
        "INDETERMINATE"
    };
    Ok((state, response))
}

struct Cascade {
    budget: i64,
    amplification: i64,
}

fn cascade(obj: &Map<String, Value>) -> Result<Cascade, String> {
    Ok(Cascade {
        budget: positive(
            obj,
            "max_recruitment_budget",
            "max_recruitment_budget must be integer >= 1",
        )?,
        amplification: positive(
            obj,
            "amplification_factor",
            "amplification_factor must be integer >= 1",
        )?,
    })
}

fn complement(c: &Cascade, triggers: i64) -> Result<Value, String> {
    if triggers <= 0 {
        return Ok(json!({
            "initial_triggers": 0,
            "recruited_effectors": 0,
            "max_recruitment_budget": c.budget,
            "reached_terminal_mac": false,
            "budget_exhausted": false,
            "stage": "C1_INITIATION",
            "authority_effect": "None",
        }));
    }
    let potential = triggers
        .checked_mul(c.amplification)
        .ok_or("initial_triggers * amplification_factor overflows")?;
    let recruited = potential.min(c.budget);
    let mac = recruited >= 3;
    let stage = if mac {
        "MAC_TERMINAL"
    } else if recruited > triggers {
        "C3_AMPLIFICATION"
    } else {
        "C1_INITIATION"
    };
    Ok(json!({
        "initial_triggers": triggers,
        "recruited_effectors": recruited,
        "max_recruitment_budget": c.budget,
        "reached_terminal_mac": mac,
        "budget_exhausted": potential >= c.budget,
        "stage": stage,
        "authority_effect": "None",
    }))
}

fn window(obj: &Map<String, Value>) -> Result<(usize, usize), String> {
    let size = positive(obj, "window_size", "window_size must be integer >= 1")?;
    let stride = positive(obj, "stride", "stride must be integer >= 1")?;
    Ok((size as usize, stride as usize))
}

/// Overlapping windows over the payload's Unicode scalar values.
fn mhc(size: usize, stride: usize, payload: &str) -> Vec<Value> {
    let chars: Vec<char> = payload.chars().collect();
    let total = chars.len();
    let mut slices = Vec::new();
    let mut start = 0;
    while start < total {
        let end = (start + size).min(total);
        slices.push(json!({
            "slice_index": slices.len(),
            "start_offset": start,
            "end_offset": end,
            "content": chars[start..end].iter().collect::<String>(),
        }));
        if end == total {
            break;
        }
        start += stride;
    }
    slices
}

fn delay(obj: &Map<String, Value>) -> Result<(i64, i64), String> {
    let required = positive(
        obj,
        "required_delay_steps",
        "required_delay_steps must be integer >= 1",
    )?;
    let observed = int(obj, "observed")?;
    if observed < 0 {
        return Err("observed must be a non-negative integer".to_owned());
    }
    Ok((observed, required))
}

fn turn(obj: &Map<String, Value>) -> Answer {
    let phi1 = int(obj, "current_phi1")?;
    let diff = text(obj, "proposed_diff")?;
    let epitopes = get(obj, "signal1_epitopes")?
        .as_array()
        .ok_or("signal1_epitopes must be an array")?
        .iter()
        .map(|v| {
            v.as_str()
                .map(str::to_owned)
                .ok_or("signal1_epitopes must hold strings")
        })
        .collect::<Result<Vec<_>, _>>()?;
    let s2 = signal2(get(obj, "signal2")?)?;
    let votes = int(obj, "detector_votes")?;
    let (size, stride) = window(object(get(obj, "mhc")?, "mhc")?)?;
    let quorum = hill(object(get(obj, "allostery")?, "allostery")?)?;
    let (observed, required) = delay(object(get(obj, "proofreading")?, "proofreading")?)?;
    let effectors = cascade(object(get(obj, "complement")?, "complement")?)?;

    let slices = mhc(size, stride, diff).len();
    let treg_active = phi1 == 0;
    let (quorum_state, _) = allostery(&quorum, votes)?;
    let (confirmed, update) = match epitopes.first() {
        Some(first) => {
            let count = observed + 1;
            (
                count >= required,
                json!({"finding_key": format!("epitope_{first}"), "observed": count}),
            )
        }
        None => (false, Value::Null),
    };
    let effective = if treg_active && s2.is_none() {
        0
    } else {
        epitopes.len()
    };
    let danger = danger_gate(effective, s2.as_ref());
    let quarantined = danger["decision"] == "QUARANTINED";
    let (recruited, exhausted) = if quarantined {
        let receipt = complement(&effectors, epitopes.len() as i64)?;
        (
            receipt["recruited_effectors"].clone(),
            receipt["budget_exhausted"].clone(),
        )
    } else {
        (json!(0), json!(false))
    };
    Ok(json!({
        "quarantined": quarantined,
        "disposition": danger["disposition"],
        "decision": danger["decision"],
        "slices_presented": slices,
        "treg_suppression_active": treg_active,
        "quorum_state": quorum_state,
        "proofreading_confirmed": confirmed,
        "complement_effectors": recruited,
        "complement_budget_exhausted": exhausted,
        "rationale": danger["rationale"],
        "authority_effect": "None",
        "proofreading_update": update,
    }))
}

fn decide(request: &Value) -> Answer {
    let obj = object(request, "request")?;
    match text(obj, "operation")? {
        "danger_gate" => {
            let count = int(obj, "signal1_count")?;
            if count < 0 {
                return Err("signal1_count must be non-negative".to_owned());
            }
            let s2 = signal2(get(obj, "signal2")?)?;
            Ok(danger_gate(count as usize, s2.as_ref()))
        }
        "allostery" => {
            let (state, response) = allostery(&hill(obj)?, int(obj, "theta")?)?;
            Ok(json!({"state": state, "response": canonical(&response)}))
        }
        "complement" => complement(&cascade(obj)?, int(obj, "initial_triggers")?),
        "mhc" => {
            let (size, stride) = window(obj)?;
            Ok(json!({"slices": mhc(size, stride, text(obj, "payload")?)}))
        }
        "proofread" => {
            let (observed, required) = delay(obj)?;
            Ok(json!({"observed": observed + 1, "confirmed": observed + 1 >= required}))
        }
        "proofread_status" => {
            let (observed, required) = delay(obj)?;
            Ok(json!({"confirmed": observed >= required}))
        }
        "turn" => turn(obj),
        other => Err(format!("unknown operation {other}")),
    }
}

/// Decide one request; an input the rule cannot read is a typed refusal.
pub fn evaluate(request: &Value) -> Value {
    match decide(request) {
        Ok(value) => value,
        Err(message) => json!({"refusal": {"code": INVALID_INPUT, "message": message}}),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const GOLDEN: &str = include_str!(
        "../../tests/omega_epistemic_immune_system/fixtures/pfp_immune_turn_loop_golden.json"
    );

    #[test]
    fn frozen_python_cases_are_reproduced() {
        let doc: Value = serde_json::from_str(GOLDEN).unwrap();
        let cases = doc["cases"].as_array().unwrap();
        assert!(cases.len() > 400);
        for case in cases {
            assert_eq!(
                evaluate(&case["request"]),
                case["expected"],
                "{}",
                case["request"]
            );
        }
    }

    #[test]
    fn signal1_alone_never_quarantines() {
        for count in 0..4 {
            let v = danger_gate(count, None);
            assert_ne!(v["decision"], "QUARANTINED");
            assert_eq!(v["is_refusal"], false);
        }
    }

    #[test]
    fn malformed_requests_are_refused() {
        for request in [
            json!([]),
            json!({"operation": "nope"}),
            json!({"operation": "mhc", "window_size": 0, "stride": 1, "payload": "x"}),
            json!({"operation": "danger_gate", "signal1_count": 1, "signal2": {"danger_type": "t", "severity": "HUGE", "defect_count": 1}}),
            json!({"operation": "allostery", "hill_coefficient": 5000, "kd": 2, "quiescent_ceiling": "1/4", "active_floor": "3/4", "theta": 1}),
        ] {
            assert_eq!(
                evaluate(&request)["refusal"]["code"],
                INVALID_INPUT,
                "{request}"
            );
        }
    }
}
