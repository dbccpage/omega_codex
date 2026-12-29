//! Host seam for the bounded priced-observation planner
//! `wdp::observation_cost` (ticket ANOM-INT-041).
//!
//! `wdp_observation_cost_solve` proposes the complete fixed-suite and adaptive
//! tables; `wdp_observation_cost_verify` replays a proposed certificate against
//! the same instance. Prices are canonical rational strings; a decimal,
//! exponent, sign or JSON number is refused, so no float enters. Solving is a
//! proposal and verification is a check; neither authorizes anything.
//! AuthorityEffect: None.
use r#type::exact_domain::{DomainError, INSTRUMENT_COST};
use wdp::observation_cost::{
    certificate_json, parse_canonical_rational, solve, verify_certificate_json, Instrument,
    ObservationInstance,
};
use serde_json::{json, Map, Value};

const INVALID: &str = "WDP_OBSERVATION_REQUEST_INVALID";

fn exact_keys<'a>(value: &'a Value, expected: &[&str]) -> Result<&'a Map<String, Value>, String> {
    let fields = value.as_object().ok_or(INVALID)?;
    if fields.len() != expected.len() || !expected.iter().all(|key| fields.contains_key(*key)) {
        return Err(INVALID.into());
    }
    Ok(fields)
}

fn labels(value: &Value) -> Result<Vec<String>, String> {
    value
        .as_array()
        .ok_or(INVALID)?
        .iter()
        .map(|item| {
            item.as_str()
                .map(str::to_string)
                .ok_or_else(|| INVALID.to_string())
        })
        .collect()
}

fn instance(fields: &Map<String, Value>) -> Result<ObservationInstance, String> {
    let instruments = fields["instruments"]
        .as_array()
        .ok_or(INVALID)?
        .iter()
        .map(|item| {
            let item = exact_keys(item, &["name", "outcomes", "cost"])?;
            let cost = item["cost"]
                .as_str()
                .ok_or("WDP_OBSERVATION_PRICE_NOT_RATIONAL_TEXT")?;
            let parsed = parse_canonical_rational(cost)
                .map_err(|_| "WDP_OBSERVATION_PRICE_NOT_RATIONAL_TEXT".to_string())?;
            // The same input admission domain as the context seam (IC-3a):
            // one ingress policy for instrument costs on every host path.
            INSTRUMENT_COST.check_text(cost).map_err(|e| {
                match e {
                    DomainError::FloatShaped { .. } => "WDP_OBSERVATION_PRICE_FLOAT_SHAPED",
                    DomainError::OutOfDomain { .. } => "WDP_OBSERVATION_PRICE_DENOMINATOR_OUT_OF_DOMAIN",
                    DomainError::ZeroDenominator { .. } | DomainError::NotCanonical { .. } => {
                        "WDP_OBSERVATION_PRICE_NOT_RATIONAL_TEXT"
                    }
                }
                .to_string()
            })?;
            Ok(Instrument {
                name: item["name"].as_str().ok_or(INVALID)?.to_string(),
                outcomes: labels(&item["outcomes"])?,
                cost: parsed,
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    ObservationInstance::new(
        labels(&fields["states"])?,
        labels(&fields["visible"])?,
        labels(&fields["query"])?,
        instruments,
    )
    .map_err(|error| format!("WDP_OBSERVATION_INSTANCE_REFUSED: {error}"))
}

const INSTANCE_KEYS: [&str; 4] = ["states", "visible", "query", "instruments"];

/// `wdp_observation_cost_solve`: proposed certificate for a validated instance.
pub fn solve_action(payload: &Value) -> Result<Value, String> {
    let fields = exact_keys(payload, &INSTANCE_KEYS)?;
    let instance = instance(fields)?;
    Ok(json!({
        "instance_sha256": instance.instance_sha256(),
        "certificate": certificate_json(&solve(&instance)),
        "status": "PROPOSED",
        "authority_effect": "None",
    }))
}

/// `wdp_observation_cost_verify`: replay a certificate against the instance.
pub fn verify_action(payload: &Value) -> Result<Value, String> {
    let mut expected = INSTANCE_KEYS.to_vec();
    expected.push("certificate");
    let fields = exact_keys(payload, &expected)?;
    let instance = instance(fields)?;
    let verdict = verify_certificate_json(&instance, &fields["certificate"]);
    Ok(json!({
        "instance_sha256": instance.instance_sha256(),
        "accepted": verdict.accepted,
        "code": verdict.code,
        "detail": verdict.detail,
        "authority_effect": "None",
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Three states; `query` separates `a` from `b` and `c`. `cheap` splits
    /// {a} from {b, c} at 1/2; `dear` separates every state at 3.
    fn instance_payload() -> Value {
        json!({
            "states": ["a", "b", "c"],
            "visible": ["v", "v", "v"],
            "query": ["x", "y", "y"],
            "instruments": [
                {"name": "cheap", "outcomes": ["0", "1", "1"], "cost": "1/2"},
                {"name": "dear", "outcomes": ["0", "1", "2"], "cost": "3"}
            ]
        })
    }

    fn with_certificate(certificate: Value) -> Value {
        let mut payload = instance_payload();
        payload["certificate"] = certificate;
        payload
    }

    #[test]
    fn wdp_observation_cost_solve_then_verify_round_trips() {
        let solved = solve_action(&instance_payload()).expect("solve");
        assert_eq!(solved["status"], "PROPOSED");
        assert_eq!(solved["certificate"]["fixed"]["value"], "1/2");
        let verdict =
            verify_action(&with_certificate(solved["certificate"].clone())).expect("verify");
        assert_eq!(verdict["code"], "VERIFIED", "{verdict}");
        assert_eq!(verdict["accepted"], true);
        assert_eq!(verdict["instance_sha256"], solved["instance_sha256"]);
    }

    #[test]
    fn wdp_observation_cost_verify_refuses_tampered_certificate() {
        let solved = solve_action(&instance_payload()).expect("solve");
        let mut tampered = solved["certificate"].clone();
        tampered["fixed"]["value"] = json!("3");
        let verdict = verify_action(&with_certificate(tampered)).expect("verify");
        assert_eq!(verdict["accepted"], false);
        assert_ne!(verdict["code"], "VERIFIED");
    }

    #[test]
    fn wdp_observation_cost_refuses_decimal_cost() {
        for bad in [
            json!("0.5"),
            json!("1e0"),
            json!("-1/2"),
            json!("2/4"),
            json!(1),
        ] {
            let mut payload = instance_payload();
            payload["instruments"][0]["cost"] = bad.clone();
            assert_eq!(
                solve_action(&payload),
                Err("WDP_OBSERVATION_PRICE_NOT_RATIONAL_TEXT".to_string()),
                "{bad}"
            );
        }
    }

    #[test]
    fn wdp_observation_cost_admits_costs_as_the_context_seam_does() {
        let over_long = format!("1/{}", "9".repeat(78));
        for (bad, code) in [
            ("1/16777216", "WDP_OBSERVATION_PRICE_FLOAT_SHAPED"),
            ("6004799503160661/18014398509481984", "WDP_OBSERVATION_PRICE_FLOAT_SHAPED"),
            (over_long.as_str(), "WDP_OBSERVATION_PRICE_DENOMINATOR_OUT_OF_DOMAIN"),
        ] {
            let mut payload = instance_payload();
            payload["instruments"][0]["cost"] = json!(bad);
            assert_eq!(solve_action(&payload), Err(code.to_string()), "{bad}");
            let mut verify = with_certificate(json!({}));
            verify["instruments"][0]["cost"] = json!(bad);
            assert_eq!(verify_action(&verify), Err(code.to_string()), "{bad}");
        }
        let mut payload = instance_payload();
        payload["instruments"][0]["cost"] = json!("1/30000000");
        assert!(solve_action(&payload).is_ok());
    }

    #[test]
    fn wdp_observation_cost_refuses_over_cap() {
        let n = wdp::observation_cost::MAX_STATES + 1;
        let states: Vec<String> = (0..n).map(|i| format!("s{i}")).collect();
        let payload = json!({
            "states": states, "visible": vec!["v"; n], "query": vec!["q"; n],
            "instruments": [{"name": "i", "outcomes": vec!["o"; n], "cost": "1"}]
        });
        let error = solve_action(&payload).unwrap_err();
        assert!(
            error.starts_with("WDP_OBSERVATION_INSTANCE_REFUSED"),
            "{error}"
        );
    }

    #[test]
    fn wdp_observation_cost_refuses_unknown_fields() {
        let mut payload = instance_payload();
        payload["extra"] = json!(true);
        assert_eq!(solve_action(&payload), Err(INVALID.to_string()));
        assert_eq!(verify_action(&instance_payload()), Err(INVALID.to_string()));
    }
}
