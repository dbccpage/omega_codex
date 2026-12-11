//! M1 acceptance through the real seam: raw request bytes into `App::route`.
//!
//! Sections follow the tickets: EC-09a (byte admission), CTX-04 (input
//! contract IC-1 to IC-9), CTX-03 (accepted limits), CTX-01 (registry) and
//! GAP-01 (the routes). Admission cases are literal bytes; roundtrip capacity
//! cases serialize solver certificates to exercise the output/input boundary.
//! AuthorityEffect: None.

mod common;
use common::*;
use omega_symbol_game::context::observation_cost::{declared_work_units, ObservationCostSolve};
use omega_symbol_game::context::refusal::ADMISSION_CODES;
use omega_symbol_game::context::registry::{
    ContextOperation, Effects, Idempotency, OperationId, Registry,
};
use omega_symbol_game::policy::PolicyConfig;
use omega_symbol_game::server::Headers;
use omega_wdp::observation_cost::{MAX_INSTRUMENTS, MAX_PRICE_BITS, MAX_STATES};
use serde_json::Value;

const SOLVE: &str = "/v1/context/observation-cost/solve";
const VERIFY: &str = "/v1/context/observation-cost/verify";

/// WDP section 14.6: four states, distinct answers, constant report;
/// A=(0,0,1,1) price 1, B=(0,1,0,0) price 3, C=(0,0,0,1) price 3.
const GAP_INSTANCE: &str = r#"{"states":["1","2","3","4"],"visible":["v","v","v","v"],"query":["a","b","c","d"],"instruments":[{"name":"A","outcomes":["0","0","1","1"],"cost":"1"},{"name":"B","outcomes":["0","1","0","0"],"cost":"3"},{"name":"C","outcomes":["0","0","0","1"],"cost":"3"}]}"#;

fn rig_default() -> Rig {
    rig(PolicyConfig::default())
}

fn alice() -> Headers {
    headers(Some("alice"), None)
}

fn post(r: &Rig, path: &str, body: &[u8]) -> (u16, Value) {
    r.app.route("POST", path, &alice(), body)
}

fn solve_body(instance: &str) -> String {
    format!(r#"{{"instance":{instance}}}"#)
}

fn refusal(v: &Value) -> (&str, &str) {
    assert_eq!(v["outcome"]["kind"], "refused", "{v}");
    (
        v["outcome"]["code"].as_str().unwrap(),
        v["outcome"]["scope"].as_str().unwrap(),
    )
}

fn result(v: &Value) -> &Value {
    assert_eq!(v["outcome"]["kind"], "resolved", "{v}");
    &v["outcome"]["result"]
}

fn stored(name: &str) -> String {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../tests/omega_wdp/data/wdp_finite_observation_certificates.json"
    );
    let bundle: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    bundle[name]["input"].to_string()
}

// ------------------------------------------------------------------ EC-09a

#[test]
fn ec09a_refuses_each_malformed_body_by_code() {
    let r = rig_default();
    let cases: [(&[u8], &str); 11] = [
        (br#"{"instance":1,"instance":2}"#, "DUPLICATE_KEY"),
        (br#"{"instance":{"states":[],"visible":[],"query":[],"instruments":[{"name":"m","outcomes":[],"cost":"1","cost":"2"}]}}"#, "DUPLICATE_KEY"),
        (br#"{"instance":{"a":1,"a":2}}"#, "DUPLICATE_KEY"),
        (b"\xEF\xBB\xBF{\"instance\":{}}", "UTF8_BOM_FORBIDDEN"),
        (br#"{"instance":1.0}"#, "FLOAT_FORBIDDEN"),
        (br#"{"instance":1e3}"#, "FLOAT_FORBIDDEN"),
        (br#"{"instance":-0}"#, "NEGATIVE_ZERO_FORBIDDEN"),
        (br#"{"instance":12345678901234567}"#, "INTEGER_LEXEME_TOO_LONG"),
        (b"{\"instance\":{}}\r\n", "CARRIAGE_RETURN_FORBIDDEN"),
        (b"{\"instance\":\xff}", "INVALID_UTF8"),
        (br#"{"instance":9999999999999999}"#, "INTEGER_OUT_OF_RANGE"),
    ];
    for (body, code) in cases {
        let (status, v) = post(&r, SOLVE, body);
        assert_eq!(status, 422, "{v}");
        assert_eq!(refusal(&v).0, code, "{}", String::from_utf8_lossy(body));
        assert_eq!(v["authority_effect"], "None");
    }
}

#[test]
fn ec09a_one_byte_over_the_limit_is_refused_and_the_limit_itself_admitted() {
    let r = rig_default();
    let limit = 1_048_576;
    let padded = |total: usize| {
        let head = r#"{"instance":""#;
        let tail = r#""}"#;
        format!(
            "{head}{}{tail}",
            "x".repeat(total - head.len() - tail.len())
        )
    };
    let (status, v) = post(&r, SOLVE, padded(limit + 1).as_bytes());
    assert_eq!((status, refusal(&v).0), (413, "INPUT_TOO_LARGE"));
    // Exactly at the limit, admission passes and the typed command refuses.
    let (status, v) = post(&r, SOLVE, padded(limit).as_bytes());
    assert_eq!((status, refusal(&v)), (422, ("WRONG_TYPE", "instance")));
}

#[test]
fn ec09a_accepts_boundary_cases() {
    let r = rig_default();
    for body in [
        br#"{"instance":9007199254740991}"#.as_slice(),
        br#"{"instance":{}}"#,
        br#"{"instance":[]}"#,
        b"{\"instance\":\"\\ud83d\\ude00\"}",
        br#"{"instance":[[[[[[[1]]]]]]]}"#,
    ] {
        let (_, v) = post(&r, SOLVE, body);
        let code = refusal(&v).0;
        // Admitted: whatever refuses it next is the typed command, not the screen.
        assert!(
            !ADMISSION_CODES.contains(&code),
            "admission refused {}: {code}",
            String::from_utf8_lossy(body)
        );
    }
    let (_, v) = post(&r, SOLVE, br#"{"instance":[[[[[[[[1]]]]]]]]}"#);
    assert_eq!(refusal(&v).0, "JSON_DEPTH_LIMIT");
}

#[test]
fn ec09a_input_and_instance_digests_are_separate_identities() {
    let r = rig_default();
    let compact = solve_body(GAP_INSTANCE);
    let spaced = compact.replacen("{\"instance\":", "{ \"instance\" : ", 1);
    let reordered = compact.replacen(
        r#"{"states":["1","2","3","4"],"visible":["v","v","v","v"]"#,
        r#"{"visible":["v","v","v","v"],"states":["1","2","3","4"]"#,
        1,
    );
    let (_, a) = post(&r, SOLVE, compact.as_bytes());
    let (_, b) = post(&r, SOLVE, spaced.as_bytes());
    let (_, c) = post(&r, SOLVE, reordered.as_bytes());
    assert_ne!(a["input_sha256"], b["input_sha256"]);
    assert_ne!(a["input_sha256"], c["input_sha256"]);
    assert_eq!(a["instance_sha256"], b["instance_sha256"]);
    assert_eq!(a["instance_sha256"], c["instance_sha256"]);
    assert_eq!(a["instance_canon"], "omega.canon.py-sortkeys.v1");
    assert_eq!(a["outcome"], c["outcome"]);
}

// ------------------------------------------------------------------ CTX-04

#[test]
fn ic1_exact_fields() {
    let r = rig_default();
    let extra = GAP_INSTANCE.replacen(r#"{"states""#, r#"{"note":"x","states""#, 1);
    let (_, v) = post(&r, SOLVE, solve_body(&extra).as_bytes());
    assert_eq!(refusal(&v), ("UNKNOWN_FIELD", "instance.note"));
    let missing = r#"{"states":[],"visible":[],"query":[]}"#;
    let (_, v) = post(&r, SOLVE, solve_body(missing).as_bytes());
    assert_eq!(refusal(&v), ("MISSING_FIELD", "instance.instruments"));
    let tool = r#"{"states":["1"],"visible":["v"],"query":["a"],"instruments":[{"name":"m","outcomes":["0"],"cost":"1","unit":"usd"}]}"#;
    let (_, v) = post(&r, SOLVE, solve_body(tool).as_bytes());
    assert_eq!(
        refusal(&v),
        ("UNKNOWN_FIELD", "instance.instruments[0].unit")
    );
}

#[test]
fn ic2_label_identity_is_code_point_after_unescape() {
    let r = rig_default();
    let escaped = r#"{"states":["a","a"],"visible":["v","v"],"query":["x","y"],"instruments":[]}"#;
    let (_, v) = post(&r, SOLVE, solve_body(escaped).as_bytes());
    assert_eq!(refusal(&v).0, "DUPLICATE_STATE");
    // Precomposed e-acute and e plus a combining accent are different labels.
    let forms = "{\"states\":[\"\u{e9}\",\"e\u{301}\"],\"visible\":[\"v\",\"v\"],\"query\":[\"x\",\"x\"],\"instruments\":[]}";
    let (status, v) = post(&r, SOLVE, solve_body(forms).as_bytes());
    assert_eq!(status, 200, "{v}");
    assert_eq!(result(&v)["status"], "feasible");
}

#[test]
fn ic3_price_forms() {
    let r = rig_default();
    let with = |cost: &str| {
        format!(
            r#"{{"states":["1","2"],"visible":["v","v"],"query":["a","b"],"instruments":[{{"name":"m","outcomes":["0","1"],"cost":{cost}}}]}}"#
        )
    };
    for cost in [
        r#""2/4""#, r#""3/1""#, r#""+1""#, r#""-1""#, r#""1.5""#, r#""1e3""#, "1", r#""01""#,
        r#""1/0""#,
    ] {
        let (_, v) = post(&r, SOLVE, solve_body(&with(cost)).as_bytes());
        assert_eq!(
            refusal(&v),
            ("PRICE_NOT_RATIONAL_TEXT", "instance.instruments[0].cost"),
            "{cost}"
        );
    }
    let (_, v) = post(&r, SOLVE, solve_body(&with(r#""0""#)).as_bytes());
    assert_eq!(refusal(&v).0, "BAD_PRICE");
    let big = format!(r#""{}""#, "1".to_owned() + &"0".repeat(78));
    let (_, v) = post(&r, SOLVE, solve_body(&with(&big)).as_bytes());
    assert_eq!(
        refusal(&v).0,
        "BAD_PRICE",
        "a numerator over {MAX_PRICE_BITS} bits"
    );
    let (_, v) = post(&r, SOLVE, solve_body(&with(r#""7/3""#)).as_bytes());
    assert_eq!(result(&v)["fixed_value"], "7/3");
}

#[test]
fn ic3a_float_shaped_and_over_long_costs_are_refused() {
    let r = rig_default();
    let over_long = format!("1/{}", "9".repeat(78));
    let with = |cost: &str| {
        format!(
            r#"{{"states":["1","2"],"visible":["v","v"],"query":["a","b"],"instruments":[{{"name":"m","outcomes":["0","1"],"cost":"{cost}"}}]}}"#
        )
    };
    for (cost, code) in [
        (
            "33333333333333333333/100000000000000000000",
            "PRICE_FLOAT_SHAPED",
        ),
        ("6004799503160661/18014398509481984", "PRICE_FLOAT_SHAPED"),
        ("1/16777216", "PRICE_FLOAT_SHAPED"),
        (over_long.as_str(), "PRICE_DENOMINATOR_OUT_OF_DOMAIN"),
    ] {
        let (status, v) = post(&r, SOLVE, solve_body(&with(cost)).as_bytes());
        assert_eq!(status, 422, "{cost}");
        assert_eq!(
            refusal(&v),
            (code, "instance.instruments[0].cost"),
            "{cost}"
        );
    }
    let (_, v) = post(&r, SOLVE, solve_body(&with("1/30000000")).as_bytes());
    assert_eq!(result(&v)["fixed_value"], "1/30000000");
}

#[test]
fn ic4_caps_refuse_and_never_truncate() {
    let r = rig_default();
    let n = MAX_STATES + 1;
    let list = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<Vec<_>>().join(",");
    let eleven = format!(
        r#"{{"states":[{}],"visible":[{}],"query":[{}],"instruments":[]}}"#,
        list(&|i| format!("\"s{i}\"")),
        list(&|_| "\"v\"".into()),
        list(&|i| format!("\"q{i}\""))
    );
    let (status, v) = post(&r, SOLVE, solve_body(&eleven).as_bytes());
    assert_eq!(status, 422);
    assert_eq!(refusal(&v).0, "CAP_EXCEEDED");
    assert_ne!(v["outcome"]["kind"], "residual");
    let instruments = (0..=MAX_INSTRUMENTS)
        .map(|i| format!(r#"{{"name":"m{i}","outcomes":["0"],"cost":"1"}}"#))
        .collect::<Vec<_>>()
        .join(",");
    let thirteen = format!(
        r#"{{"states":["1"],"visible":["v"],"query":["a"],"instruments":[{instruments}]}}"#
    );
    let (_, v) = post(&r, SOLVE, solve_body(&thirteen).as_bytes());
    assert_eq!(refusal(&v).0, "CAP_EXCEEDED");
}

#[test]
fn ic5_pairs_are_derived_and_the_legacy_form_is_refused() {
    let r = rig_default();
    let legacy = r#"{"states":["1","2"],"visible":["v","v"],"query":["a","b"],"instruments":[],"pairs_to_separate":[["1","2"]]}"#;
    let (_, v) = post(&r, SOLVE, solve_body(legacy).as_bytes());
    assert_eq!(refusal(&v), ("UNKNOWN_FIELD", "instance.pairs_to_separate"));
    // Same visible report and same answer: nothing to separate, so value 0.
    let resolved = r#"{"states":["1","2"],"visible":["v","v"],"query":["a","a"],"instruments":[]}"#;
    let (_, v) = post(&r, SOLVE, solve_body(resolved).as_bytes());
    assert_eq!(
        (
            result(&v)["fixed_value"].as_str(),
            result(&v)["adaptive_value"].as_str()
        ),
        (Some("0"), Some("0"))
    );
    // Different visible reports resolve the pair for free.
    let (_, v) = post(
        &r,
        SOLVE,
        solve_body(&stored("visible_report_resolves")).as_bytes(),
    );
    assert_eq!(result(&v)["fixed_value"], "0");
}

#[test]
fn ic6_empty_instance_and_infeasible_instance() {
    let r = rig_default();
    let empty = r#"{"states":[],"visible":[],"query":[],"instruments":[]}"#;
    let (_, v) = post(&r, SOLVE, solve_body(empty).as_bytes());
    assert_eq!(
        (
            result(&v)["fixed_value"].as_str(),
            result(&v)["adaptive_value"].as_str()
        ),
        (Some("0"), Some("0"))
    );
    let (status, v) = post(
        &r,
        SOLVE,
        solve_body(&stored("infeasible_miniature")).as_bytes(),
    );
    assert_eq!(status, 200);
    let out = result(&v);
    assert_eq!(out["status"], "infeasible");
    assert_eq!(out["witness_pair"], serde_json::json!(["1", "2"]));
    assert_eq!(out["certificate"]["fixed"]["value"], Value::Null);
    assert_eq!(out["certificate"]["adaptive"]["value"], Value::Null);
}

#[test]
fn ic7_tie_break_is_part_of_result_identity() {
    let r = rig_default();
    // Two equal instruments that each separate the only pair.
    let tied = r#"{"states":["1","2"],"visible":["v","v"],"query":["a","b"],"instruments":[{"name":"p","outcomes":["0","1"],"cost":"2"},{"name":"q","outcomes":["0","1"],"cost":"2"}]}"#;
    let (_, v) = post(&r, SOLVE, solve_body(tied).as_bytes());
    let cert = &result(&v)["certificate"];
    assert_eq!(cert["fixed"]["suite_mask"], 1, "lowest mask among minima");
    let root = cert["adaptive"]["table"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["mask"] == 3)
        .unwrap();
    assert_eq!(root["choice"], 0, "lowest instrument index among minima");
}

#[test]
fn ic8_two_identities() {
    let r = rig_default();
    let (_, v) = post(&r, SOLVE, solve_body(GAP_INSTANCE).as_bytes());
    let input = v["input_sha256"].as_str().unwrap();
    let instance = v["instance_sha256"].as_str().unwrap();
    assert_eq!(input.len(), 64);
    assert_eq!(instance, result(&v)["certificate"]["instance_sha256"]);
    assert_ne!(input, instance);
}

#[test]
fn ic9_result_encoding() {
    let r = rig_default();
    let (_, v) = post(&r, SOLVE, solve_body(GAP_INSTANCE).as_bytes());
    let out = result(&v);
    assert_eq!(out["fixed_value"], "7");
    assert_eq!(out["adaptive_value"], "4");
    for row in out["certificate"]["fixed"]["table"].as_array().unwrap() {
        assert!(row["cost"].is_string(), "{row}");
    }
}

// ------------------------------------------------------------------ CTX-03

#[test]
fn ctx03_unsupported_limits_are_refused_by_name() {
    let r = rig_default();
    for field in [
        "max_wall_seconds",
        "max_cost_microusd",
        "stop_handle",
        "allow_paid",
    ] {
        let body = format!(r#"{{"instance":{GAP_INSTANCE},"limits":{{"{field}":"10"}}}}"#);
        let (status, v) = post(&r, SOLVE, body.as_bytes());
        assert_eq!(status, 422);
        assert_eq!(
            refusal(&v),
            ("LIMIT_UNSUPPORTED", format!("limits.{field}").as_str())
        );
    }
}

#[test]
fn ctx03_work_units_are_exact_and_enforced() {
    assert_eq!(declared_work_units(4, 3), 8 + 16);
    assert_eq!(
        declared_work_units(MAX_STATES, MAX_INSTRUMENTS),
        4096 + 1024
    );
    let r = rig_default();
    let body =
        |max: &str| format!(r#"{{"instance":{GAP_INSTANCE},"limits":{{"max_work_units":{max}}}}}"#);
    let (_, v) = post(&r, SOLVE, body(r#""24""#).as_bytes());
    assert_eq!(v["accepted_limits"]["work_units"]["declared"], "24");
    assert_eq!(v["accepted_limits"]["work_units"]["max"], "24");
    assert_eq!(result(&v)["adaptive_value"], "4");
    let (_, v) = post(&r, SOLVE, body(r#""23""#).as_bytes());
    assert_eq!(refusal(&v).0, "WORK_LIMIT_BELOW_DECLARED");
    let (_, v) = post(&r, SOLVE, body("24").as_bytes());
    assert_eq!(refusal(&v), ("WRONG_TYPE", "limits.max_work_units"));
    let (_, v) = post(&r, SOLVE, solve_body(GAP_INSTANCE).as_bytes());
    assert_eq!(v["accepted_limits"]["work_units"]["max"], Value::Null);
    assert_eq!(
        v["accepted_limits"].as_object().unwrap().len(),
        1,
        "only enforced limits are listed"
    );
}

// ------------------------------------------------------------------ CTX-01

#[test]
fn ctx01_declaration_reads_caps_from_the_solver() {
    let d = ObservationCostSolve::declaration();
    assert_eq!(d.effects, Effects::None);
    assert_eq!(
        d.effects.recovery(),
        None,
        "a pure operation needs no recovery"
    );
    assert_eq!(d.idempotency, Idempotency::PureByInputDigest);
    assert_eq!(
        (
            d.budget.max_states,
            d.budget.max_instruments,
            d.budget.max_price_bits
        ),
        (MAX_STATES, MAX_INSTRUMENTS, MAX_PRICE_BITS)
    );
    assert_eq!(d.codex_claims, &["GEN-WDP-47"]);
    for id in OperationId::ALL {
        assert_eq!(Registry::declaration(id).id, id);
        assert_eq!(OperationId::from_path(id.as_str()), Some(id));
    }
}

#[test]
fn ctx01_unknown_operation_is_refused() {
    let r = rig_default();
    let (status, v) = post(
        &r,
        "/v1/context/observation-cost/approve",
        solve_body(GAP_INSTANCE).as_bytes(),
    );
    assert_eq!(status, 404);
    assert_eq!(refusal(&v).0, "UNKNOWN_OPERATION");
}

// ------------------------------------------------------------------ GAP-01

#[test]
fn gap01_section_14_6_values() {
    let r = rig_default();
    let (status, v) = post(&r, SOLVE, solve_body(GAP_INSTANCE).as_bytes());
    assert_eq!(status, 200, "{v}");
    assert_eq!(v["schema"], "omega.context.response.v1");
    assert_eq!(v["operation"], "observation-cost/solve");
    assert_eq!(v["record_ref"], Value::Null);
    let out = result(&v);
    assert_eq!(
        (
            out["status"].as_str(),
            out["fixed_value"].as_str(),
            out["adaptive_value"].as_str()
        ),
        (Some("feasible"), Some("7"), Some("4"))
    );
}

#[test]
fn gap01_fano_integer_optimum_is_three() {
    let r = rig_default();
    let (_, v) = post(
        &r,
        SOLVE,
        solve_body(&stored("fano_integrality_gap")).as_bytes(),
    );
    assert_eq!(result(&v)["fixed_value"], "3");
}

#[test]
fn gap01_verify_replays_and_rejects_a_tampered_certificate() {
    let r = rig_default();
    let (_, solved) = post(&r, SOLVE, solve_body(GAP_INSTANCE).as_bytes());
    let cert = result(&solved)["certificate"].to_string();
    let body = format!(r#"{{"instance":{GAP_INSTANCE},"certificate":{cert}}}"#);
    let (status, v) = post(&r, VERIFY, body.as_bytes());
    assert_eq!(status, 200);
    assert_eq!(result(&v)["status"], "verified");
    assert_eq!(result(&v)["code"], "VERIFIED");
    let tampered = cert.replacen(r#""value":"7""#, r#""value":"6""#, 1);
    assert_ne!(tampered, cert);
    let body = format!(r#"{{"instance":{GAP_INSTANCE},"certificate":{tampered}}}"#);
    let (status, v) = post(&r, VERIFY, body.as_bytes());
    assert_eq!(status, 200);
    assert_eq!(result(&v)["status"], "rejected");
    let code = result(&v)["code"].as_str().unwrap();
    assert!(
        ["INPUT_MISMATCH", "INVALID_CERTIFICATE"].contains(&code),
        "{v}"
    );
}

#[test]
fn gap01_full_shelf_certificate_fits_http_and_admission_limits() {
    let r = rig_default();
    let instruments = (0..MAX_INSTRUMENTS)
        .map(|i| serde_json::json!({"name":format!("m{i}"), "outcomes":[], "cost":"1"}))
        .collect::<Vec<_>>();
    let instance =
        serde_json::json!({"states":[],"visible":[],"query":[],"instruments":instruments});
    let solve_request = serde_json::json!({"instance":instance}).to_string();
    let (status, solved) = post(&r, SOLVE, solve_request.as_bytes());
    assert_eq!(status, 200, "{solved}");
    let verify_request = serde_json::json!({
        "instance":instance, "certificate":result(&solved)["certificate"]
    })
    .to_string();
    assert!(
        verify_request.len() > 64 * 1024,
        "exercise the old transport ceiling"
    );
    assert!(verify_request.len() <= omega_symbol_game::server::body_limit(VERIFY));
    assert_eq!(omega_symbol_game::server::body_limit(SOLVE), 1_048_576);
    let (status, verified) = post(&r, VERIFY, verify_request.as_bytes());
    assert_eq!(status, 200, "{verified}");
    assert_eq!(result(&verified)["status"], "verified");
}

#[test]
fn gap01_maximum_price_bits_certificate_round_trips() {
    use num_bigint::BigInt;
    use num_traits::Zero;

    fn gcd(mut a: BigInt, mut b: BigInt) -> BigInt {
        while !b.is_zero() {
            let remainder = &a % &b;
            a = b;
            b = remainder;
        }
        a
    }

    // Pairwise-coprime denominators make subset sums reach the large exact
    // rational encodings permitted by the input price bit cap.
    let mut denominators: Vec<BigInt> = Vec::new();
    let mut candidate = (BigInt::from(1u8) << MAX_PRICE_BITS as usize) - 1u8;
    while denominators.len() < MAX_INSTRUMENTS {
        if denominators
            .iter()
            .all(|d| gcd(candidate.clone(), d.clone()) == BigInt::from(1u8))
        {
            denominators.push(candidate.clone());
        }
        candidate -= 2u8;
    }
    let instruments = denominators.iter().enumerate().map(|(i, d)| {
        serde_json::json!({"name":format!("m{i}"),"outcomes":[],"cost":format!("1/{d}")})
    }).collect::<Vec<_>>();
    let instance =
        serde_json::json!({"states":[],"visible":[],"query":[],"instruments":instruments});
    let r = rig_default();
    let solve_request = serde_json::json!({"instance":instance}).to_string();
    let (status, solved) = post(&r, SOLVE, solve_request.as_bytes());
    assert_eq!(status, 200, "{solved}");
    let verify_request = serde_json::json!({
        "instance":instance,"certificate":result(&solved)["certificate"]
    })
    .to_string();
    assert!(
        verify_request.len() > 1_048_576,
        "exercise the old admission ceiling"
    );
    assert!(verify_request.len() <= omega_symbol_game::server::body_limit(VERIFY));
    let (status, verified) = post(&r, VERIFY, verify_request.as_bytes());
    assert_eq!(status, 200, "{verified}");
    assert_eq!(result(&verified)["status"], "verified");
}

#[test]
fn ec09a_verify_refuses_one_byte_above_its_own_limit() {
    let r = rig_default();
    let limit = omega_symbol_game::server::body_limit(VERIFY);
    assert_eq!(limit, 16 * 1024 * 1024);
    let body = vec![b' '; limit + 1];
    let (status, refused) = post(&r, VERIFY, &body);
    assert_eq!(status, 413);
    assert_eq!(refusal(&refused).0, "INPUT_TOO_LARGE");
}

#[test]
fn gap01_verify_body_fields_are_exact() {
    let r = rig_default();
    let (_, solved) = post(&r, SOLVE, solve_body(GAP_INSTANCE).as_bytes());
    let cert = result(&solved)["certificate"].to_string();
    // Verify needs the certificate; solve and verify have separate field sets.
    let (status, v) = post(&r, VERIFY, solve_body(GAP_INSTANCE).as_bytes());
    assert_eq!(status, 422);
    assert_eq!(refusal(&v), ("MISSING_FIELD", "certificate"));
    let extra = format!(r#"{{"instance":{GAP_INSTANCE},"certificate":{cert},"note":"x"}}"#);
    let (status, v) = post(&r, VERIFY, extra.as_bytes());
    assert_eq!(status, 422);
    assert_eq!(refusal(&v), ("UNKNOWN_FIELD", "note"));
    let with_cert = format!(r#"{{"instance":{GAP_INSTANCE},"certificate":{cert}}}"#);
    let (status, v) = post(&r, SOLVE, with_cert.as_bytes());
    assert_eq!(status, 422);
    assert_eq!(refusal(&v), ("UNKNOWN_FIELD", "certificate"));
}

#[test]
fn gap01_identity_is_host_stamped() {
    let r = rig_default();
    let forged = format!(r#"{{"instance":{GAP_INSTANCE},"operator":"mallory"}}"#);
    let (_, v) = post(&r, SOLVE, forged.as_bytes());
    assert_eq!(refusal(&v), ("UNKNOWN_FIELD", "operator"));
    let (_, v) = post(&r, SOLVE, solve_body(GAP_INSTANCE).as_bytes());
    assert_eq!(
        v["operator"].as_str().unwrap().len(),
        64,
        "the host stamps a digest, never the raw id"
    );
    assert_ne!(v["operator"], "alice");
    let anonymous = headers(None, None);
    let (status, v) = r.app.route(
        "POST",
        SOLVE,
        &anonymous,
        solve_body(GAP_INSTANCE).as_bytes(),
    );
    assert_eq!((status, refusal(&v).0), (400, "USER_REQUIRED"));
}

#[test]
fn gap01_missing_bearer_is_unauthorized() {
    let r = rig_default();
    let h = Headers {
        authorization: None,
        user_key: None,
        user: Some("alice".into()),
        request_key: None,
    };
    let (status, _) = r
        .app
        .route("POST", SOLVE, &h, solve_body(GAP_INSTANCE).as_bytes());
    assert_eq!(status, 401);
}

#[test]
fn gap01_route_and_host_action_give_identical_certificates() {
    let r = rig_default();
    for name in [
        "fano_integrality_gap",
        "infeasible_miniature",
        "adaptive_corrected",
    ] {
        let input = stored(name);
        let (_, v) = post(&r, SOLVE, solve_body(&input).as_bytes());
        let host = omega_symbol_game::wdp_observation::solve_action(
            &serde_json::from_str(&input).unwrap(),
        )
        .unwrap();
        assert_eq!(
            result(&v)["certificate"].to_string(),
            host["certificate"].to_string(),
            "{name}"
        );
    }
}

#[test]
fn gap01_identical_input_bytes_give_identical_outcome_bytes() {
    let r = rig_default();
    let body = solve_body(GAP_INSTANCE);
    let (_, a) = post(&r, SOLVE, body.as_bytes());
    let (_, b) = post(&r, SOLVE, body.as_bytes());
    assert_eq!(a.to_string(), b.to_string());
}

// ------------------------------------------------------------------ OBL-01

#[test]
fn obl01_codex_pin_records_every_assumption_with_a_check_status() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/context/observation_cost.codex_pin.json"
    );
    let pin: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    assert_eq!(pin["schema"], "omega.context.codex_pin.v1");
    let commit = pin["codex"]["commit"].as_str().unwrap();
    assert!(
        commit.len() == 40 && commit.bytes().all(|b| b.is_ascii_hexdigit()),
        "commit pin"
    );
    let claims: Vec<&str> = pin["codex"]["claims"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c.as_str().unwrap())
        .collect();
    assert_eq!(
        claims,
        ObservationCostSolve::declaration().codex_claims,
        "the declaration and the pin name the same claims"
    );
    let files = pin["codex"]["files"].as_array().unwrap();
    assert!(!files.is_empty());
    for file in files {
        let blob = file["git_blob"].as_str().unwrap_or_default();
        let sha = file["sha256"].as_str().unwrap_or_default();
        assert!(blob.len() == 40 && sha.len() == 64, "{file}");
        assert!(
            file["path"].as_str().is_some_and(|p| !p.is_empty()),
            "{file}"
        );
    }
    let this = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../tests/omega_symbol_game/context_observation_cost.rs"
    ))
    .unwrap();
    let ids: Vec<&str> = pin["assumptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|a| a["id"].as_str().unwrap())
        .collect();
    assert_eq!(ids, ["A1", "A2", "A3", "A4", "A5", "A6", "A7", "A8"]);
    for a in pin["assumptions"].as_array().unwrap() {
        let status = a["status"].as_str().unwrap();
        assert!(
            ["checked", "relied_on", "not_checkable"].contains(&status),
            "{a}"
        );
        if status == "checked" {
            let test = a["test"]
                .as_str()
                .expect("a checked assumption names its test");
            assert!(
                this.contains(&format!("fn {test}(")),
                "{test} is not a test in this file"
            );
        }
    }
}
