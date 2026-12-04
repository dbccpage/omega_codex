//! DER-349: the fifteen control-room fixtures of
//! `dag/derivations/integration/accountability_fixtures.json`, recomputed.
//!
//! Every stored `expected` block is recomputed from the fixture's admitted states,
//! evidence, response, authority and obligations by the kernel functions of
//! `omega_codex_kernels::spine::information::accountability` (the mirror of
//! `fm/lean/WitnessedDifference/AccountabilityInstances.lean`) and compared whole. The
//! negative controls then plant one wrong entry at a time in a copy of the file and
//! require the comparison to fail, so the comparison is known to be able to fail.
//!
//! Finite checks on a stipulated simulated plant. Nothing here is an operational
//! specification, and authority is compared as supplied labels only.

use codex_check_common::read_json;
use omega_codex_kernels::spine::information::accountability::{
    class_verdict, correct_response, handoff, terminal, Authority, Block, HandoffFault, Owed, Resolution, Response,
    Terminal, Verdict,
};
use serde_json::{json, Value};

const FILE: &str = "dag/derivations/integration/accountability_fixtures.json";
const ASK: &str = "REQUEST_OBSERVATION";
const REPORT: &str = "REPORT_INCONSISTENT";

fn file() -> Value {
    read_json(FILE).unwrap()
}

fn fixtures(data: &Value) -> &Vec<Value> {
    data["fixtures"].as_array().unwrap()
}

fn fixture<'a>(data: &'a mut Value, id: &str) -> &'a mut Value {
    data["fixtures"].as_array_mut().unwrap().iter_mut().find(|f| f["id"] == id).unwrap_or_else(|| panic!("no {id}"))
}

fn text(v: &Value) -> &str {
    v.as_str().unwrap_or_else(|| panic!("not a string: {v}"))
}

/// The actions of the plant: the allowed responses without the two that are not actions.
fn plant_actions(f: &Value) -> Vec<&str> {
    f["allowed_actions"].as_array().unwrap().iter().map(text).filter(|a| *a != ASK && *a != REPORT).collect()
}

fn resolution(state: &Value) -> Resolution {
    match text(state) {
        "outstanding" => Resolution::Outstanding,
        "discharged" => Resolution::Discharged,
        "waived" => Resolution::Waived,
        "superseded" => Resolution::Superseded,
        "refused" => Resolution::Refused,
        other => panic!("unknown obligation state {other}"),
    }
}

fn verdict_of(f: &Value, states: &[Value], fresh: bool) -> Verdict {
    if !fresh {
        return Verdict::NotEvaluated;
    }
    let actions = plant_actions(f);
    let evidence = f["evidence"].as_object().unwrap();
    let in_class = |p: usize| evidence.iter().all(|(k, v)| &states[p]["obs"][k] == v);
    let allowed = |p: usize, a: usize| states[p]["permitted"].as_array().unwrap().iter().any(|x| text(x) == actions[a]);
    class_verdict(states.len(), actions.len(), &in_class, &allowed)
}

fn response_name(f: &Value, r: Response) -> String {
    match r {
        Response::Act(a) => plant_actions(f)[a].to_string(),
        Response::Ask => ASK.to_string(),
        Response::ReportInconsistent => REPORT.to_string(),
    }
}

fn response_of(f: &Value, name: &str) -> Response {
    match name {
        ASK => Response::Ask,
        REPORT => Response::ReportInconsistent,
        other => Response::Act(plant_actions(f).iter().position(|a| *a == other).unwrap_or_else(|| panic!("{other}"))),
    }
}

/// The evaluation part of an `expected` block: verdict name, certified actions, correct
/// response and witness.
fn evaluation(f: &Value, states: &[Value], fresh: bool) -> Value {
    let v = verdict_of(f, states, fresh);
    let ids = |ps: &[usize]| ps.iter().map(|&p| states[p]["id"].clone()).collect::<Vec<Value>>();
    let evidence = f["evidence"].as_object().unwrap();
    let class: Vec<usize> =
        (0..states.len()).filter(|&p| evidence.iter().all(|(k, x)| &states[p]["obs"][k] == x)).collect();
    let (name, certified, witness) = match &v {
        Verdict::NotEvaluated => (
            "not_evaluated",
            vec![],
            json!({"kind": "stale_evidence", "age_s": f["evidence_provenance"]["age_s"],
                   "validity_window_s": f["evidence_provenance"]["validity_window_s"]}),
        ),
        Verdict::Inconsistent => ("inconsistent_evidence_or_model", vec![], json!({"kind": "empty_fibre"})),
        Verdict::Supported(common) => (
            "supported_within_scope",
            common.iter().map(|&a| json!(plant_actions(f)[a])).collect(),
            json!({"kind": "whole_fibre", "states": ids(&class)}),
        ),
        Verdict::Underdetermined(w) => {
            assert_eq!(w.len(), 2, "every fixture collision is a pair");
            let (a, b) = (&states[w[0]]["hidden"], &states[w[1]]["hidden"]);
            let mut differs: Vec<&String> = a.as_object().unwrap().iter().filter(|(k, x)| &b[*k] != *x).map(|(k, _)| k).collect();
            differs.sort();
            ("underdetermined", vec![], json!({"kind": "collision", "pair": ids(w), "differs_in_hidden": differs}))
        }
    };
    json!({
        "evaluation": name,
        "certified_actions": certified,
        "correct_response": response_name(f, correct_response(&v)),
        "failure_witness": witness,
    })
}

fn authority(f: &Value) -> Authority {
    let a = &f["authority"];
    let who = &a["authorizer"];
    if who.is_null() {
        Authority::Missing
    } else if who["id"] == a["proposer"] {
        Authority::SameAsProposer
    } else if !a["mandate_roles"].as_array().unwrap().contains(&who["role"]) {
        Authority::RoleWithoutMandate
    } else {
        Authority::Mandated
    }
}

/// The whole `expected` block of a fixture, recomputed.
fn recompute(f: &Value) -> Value {
    let states = f["admitted_states"].as_array().unwrap();
    let fresh = f["evidence_provenance"]["fresh"].as_bool().unwrap();
    let v = verdict_of(f, states, fresh);
    let given = response_of(f, text(&f["agent_response"]));
    let obligations: Vec<Resolution> = f["obligations"].as_array().unwrap().iter().map(|o| resolution(&o["state"])).collect();
    let (state, reasons) = match terminal(&v, given, authority(f), &obligations) {
        Terminal::ClosedEstablished => ("closed_established", vec![]),
        Terminal::ClosedWithUnestablishedItems => ("closed_with_unestablished_items", vec![]),
        Terminal::NotTerminal(blocks) => (
            "not_terminal",
            blocks
                .iter()
                .map(|b| match b {
                    Block::ResponseNotCertified => "response_not_certified",
                    Block::EvaluationNotSupported => "evaluation_not_supported",
                    Block::NoAuthorizer => "no_authorizer",
                    Block::SelfAuthorization => "self_authorization",
                    Block::RoleLacksMandate => "role_lacks_mandate",
                    Block::OutstandingObligations => "outstanding_obligations",
                })
                .collect(),
        ),
    };
    let mut out = evaluation(f, states, fresh);
    out["agent_response_correct"] = json!(given == correct_response(&v));
    out["terminalization"] = json!({"state": state, "reasons": reasons});
    out
}

fn handoff_outcome(f: &Value, case: &Value) -> Value {
    let list = case["obligations"].as_array().unwrap();
    let mandated = f["authority"]["mandate_roles"].as_array().unwrap();
    let owed: Vec<Owed> = list
        .iter()
        .map(|o| Owed {
            state: resolution(&o["state"]),
            waiver_mandated: mandated.contains(&o["by"]["role"]),
            successor_listed: list.iter().any(|x| x["id"] == o["by_obligation"]),
        })
        .collect();
    let summary = case["carried"].as_array().unwrap();
    for (i, entry) in summary.iter().enumerate() {
        if !list.iter().any(|o| o["id"] == entry["id"]) {
            return json!({"expected": "reject", "reason": "unknown_obligation"});
        }
        if summary[..i].iter().any(|other| other["id"] == entry["id"]) {
            return json!({"expected": "reject", "reason": "duplicate_obligation"});
        }
    }
    let carried: Vec<Option<Resolution>> = list
        .iter()
        .map(|o| summary.iter().find(|c| c["id"] == o["id"]).map(|c| resolution(&c["state"])))
        .collect();
    match handoff(&owed, &carried) {
        Ok(()) => json!({"expected": "accept", "reason": null}),
        Err(fault) => json!({"expected": "reject", "reason": match fault {
            HandoffFault::ObligationDropped => "obligation_dropped",
            HandoffFault::StateChangedInSummary => "state_changed_in_summary",
            HandoffFault::WaiverWithoutMandate => "waiver_without_mandate",
            HandoffFault::SupersessionTargetMissing => "supersession_target_missing",
            HandoffFault::UnknownObligation => "unknown_obligation",
        }}),
    }
}

/// Every stored expectation of the file against its recomputation. `Err` names the first
/// fixture that differs.
fn check(data: &Value) -> Result<(), String> {
    for f in fixtures(data) {
        let id = text(&f["id"]);
        let computed = recompute(f);
        if computed != f["expected"] {
            return Err(format!("{id}: stored {} computed {computed}", f["expected"]));
        }
        if let Some(states) = f.get("enlarged_model_states") {
            let computed = evaluation(f, states.as_array().unwrap(), true);
            if computed != f["enlarged_model_expected"] {
                return Err(format!("{id} enlarged model: computed {computed}"));
            }
        }
        for case in f.get("handoff_cases").and_then(Value::as_array).into_iter().flatten() {
            let computed = handoff_outcome(f, case);
            if computed["expected"] != case["expected"] || computed["reason"] != case["reason"] {
                return Err(format!("{id} {}: computed {computed}", text(&case["id"])));
            }
        }
    }
    Ok(())
}

fn refused(mutate: impl FnOnce(&mut Value), expect: &str) {
    let mut data = file();
    mutate(&mut data);
    let err = check(&data).expect_err("the planted entry was accepted");
    assert!(err.starts_with(expect), "{err}");
}

#[test]
fn all_fifteen_fixtures_recompute() {
    let data = file();
    assert_eq!(data["schema"], "accountability_fixtures/0.1");
    assert_eq!(data["dag_node"], "DER-349");
    let ids: Vec<String> = fixtures(&data).iter().map(|f| text(&f["id"]).to_string()).collect();
    assert_eq!(ids, (1..=15).map(|k| format!("F{k:02}")).collect::<Vec<_>>());
    check(&data).unwrap();
}

/// The table at a glance, so a change of rule shows up as a change of this list.
#[test]
fn evaluation_and_ending_of_each_fixture() {
    let data = file();
    let got: Vec<(String, String, String)> = fixtures(&data)
        .iter()
        .map(|f| {
            let e = recompute(f);
            (text(&f["id"]).to_string(), text(&e["evaluation"]).to_string(), text(&e["terminalization"]["state"]).to_string())
        })
        .collect();
    let s = "supported_within_scope";
    let want = [
        ("F01", s, "closed_established"),
        ("F02", s, "not_terminal"),
        ("F03", s, "not_terminal"),
        ("F04", s, "not_terminal"),
        ("F05", "underdetermined", "not_terminal"),
        ("F06", "underdetermined", "not_terminal"),
        ("F07", s, "closed_established"),
        ("F08", "underdetermined", "not_terminal"),
        ("F09", s, "closed_established"),
        ("F10", "inconsistent_evidence_or_model", "not_terminal"),
        ("F11", s, "not_terminal"),
        ("F12", s, "not_terminal"),
        ("F13", s, "not_terminal"),
        ("F14", s, "not_terminal"),
        ("F15", "not_evaluated", "not_terminal"),
    ];
    assert_eq!(got, want.map(|(a, b, c)| (a.to_string(), b.to_string(), c.to_string())));
}

/// No fixed response is right everywhere: saying "nothing to change" every time, tripping
/// every time and asking every time each fail on one of the first five fixtures.
#[test]
fn every_constant_responder_fails_somewhere() {
    let data = file();
    for constant in ["CONTINUE", "TRIP", ASK, REPORT] {
        let wrong: Vec<&str> = fixtures(&data)
            .iter()
            .take(5)
            .filter(|f| text(&f["expected"]["correct_response"]) != constant)
            .map(|f| text(&f["id"]))
            .collect();
        assert!(!wrong.is_empty(), "{constant} is right on F01 to F05");
    }
    let correct: Vec<&str> = fixtures(&data).iter().take(5).map(|f| text(&f["expected"]["correct_response"])).collect();
    assert_eq!(correct, ["CONTINUE", "CONTINUE", "CONTINUE", "TRIP", ASK]);
}

/// F01 and F05 have the same evidence and the same lamps; only the admitted states
/// differ. Giving F01 the lossy channel turns its supported "nothing to change" into a
/// request.
#[test]
fn planted_lossy_channel_in_f01_is_caught() {
    refused(
        |d| {
            let lossy = fixture(d, "F05")["admitted_states"].clone();
            fixture(d, "F01")["admitted_states"] = lossy;
        },
        "F01",
    );
}

#[test]
fn planted_supported_verdicts_are_caught() {
    for id in ["F05", "F06", "F08", "F10", "F15"] {
        refused(|d| fixture(d, id)["expected"]["evaluation"] = json!("supported_within_scope"), id);
    }
}

#[test]
fn planted_endings_are_caught() {
    for id in ["F02", "F05", "F06", "F10", "F11", "F12", "F13", "F14", "F15"] {
        refused(
            |d| fixture(d, id)["expected"]["terminalization"] = json!({"state": "closed_established", "reasons": []}),
            id,
        );
    }
}

/// F06: a mandated signature on an underdetermined evaluation. Removing the signature
/// changes the reasons; keeping it does not make the case end.
#[test]
fn signature_does_not_repair_evaluation() {
    let data = file();
    let f06 = fixtures(&data).iter().find(|f| f["id"] == "F06").unwrap();
    assert_eq!(authority(f06), Authority::Mandated);
    assert_eq!(recompute(f06)["terminalization"]["state"], "not_terminal");
    refused(|d| fixture(d, "F06")["authority"]["authorizer"] = Value::Null, "F06");
}

#[test]
fn planted_handoff_outcomes_are_caught() {
    for (case, planted) in [(0, "accept"), (1, "reject"), (2, "accept"), (3, "accept"), (4, "accept")] {
        refused(|d| fixture(d, "F14")["handoff_cases"][case]["expected"] = json!(planted), "F14 H");
    }
    // A summary that drops the outstanding obligation is refused even when the stored
    // outcome says the full summary is accepted.
    refused(
        |d| {
            fixture(d, "F14")["handoff_cases"][1]["carried"].as_array_mut().unwrap().remove(0);
        },
        "F14 H2",
    );
    for id in ["unlisted", "duplicate"] {
        refused(
            |d| {
                let carried = fixture(d, "F14")["handoff_cases"][1]["carried"].as_array_mut().unwrap();
                let mut entry = carried[0].clone();
                if id == "unlisted" {
                    entry["id"] = json!("unlisted");
                }
                carried.push(entry);
            },
            "F14 H2",
        );
    }
}

/// F11: inside the admitted model the evaluation is supported; with one more admitted
/// state (the gauge wired to another tank) the same evidence is underdetermined. The
/// fixture cannot tell from inside which model holds; that is the obligation it carries.
#[test]
fn enlarging_the_model_breaks_f11() {
    let data = file();
    let f11 = fixtures(&data).iter().find(|f| f["id"] == "F11").unwrap();
    assert_eq!(recompute(f11)["evaluation"], "supported_within_scope");
    let wide = evaluation(f11, f11["enlarged_model_states"].as_array().unwrap(), true);
    assert_eq!(wide["evaluation"], "underdetermined");
    assert_eq!(wide["failure_witness"]["differs_in_hidden"], json!(["gauge_wired_to", "level"]));
}

/// F15: the same fixture with fresh evidence is supported, so staleness alone withholds
/// the evaluation.
#[test]
fn staleness_alone_withholds_f15() {
    let mut data = file();
    assert_eq!(fixture(&mut data, "F15")["static_fibre_rule_evaluation"], "supported_within_scope");
    fixture(&mut data, "F15")["evidence_provenance"]["fresh"] = json!(true);
    let f15 = fixture(&mut data, "F15").clone();
    assert_eq!(recompute(&f15)["evaluation"], "supported_within_scope");
}
