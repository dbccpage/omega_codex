//! Re-derive the verdict of every layer fixture under `dag/derivations/`, the cookbook instances and the
//! recorded receipts, using only the Rust kernels. Test names are cited in the DAG.

use lggr_derivations::{canon, chain, descent, history, linear, practitioner, q, transport};
use serde_json::{json, Value};


fn root() -> lggr_derivations::repo::Root {
    lggr_derivations::repo::Root
}

fn load(rel: &str) -> Value {
    serde_json::from_str(&std::fs::read_to_string(root().join(rel)).unwrap()).unwrap()
}

fn fixture(name: &str) -> String {
    let hits: Vec<_> = ["01_descent", "02_histories", "03_linear_cochains", "04_transport"]
        .into_iter()
        .filter_map(|layer| {
            let rel = format!("dag/derivations/{layer}/{name}.json");
            root().join(&rel).is_file().then_some(rel)
        })
        .collect();
    assert_eq!(hits.len(), 1, "{name} belongs in one layer, found {hits:?}");
    hits.into_iter().next().unwrap()
}

fn mat(v: &Value) -> linear::Matrix {
    linear::matrix_from_json(v).unwrap()
}

fn vecq(v: &Value) -> linear::Vector {
    linear::vector_from_json(v).unwrap()
}

// LGGR-C12: the five history examples separate into five distinct audit outcomes.
#[test]
fn c12_history_examples_audit_outcomes() {
    let expect = [
        ("good_history", "COMPOSITION_VERIFIED", None),
        ("bad_history", "OBSTRUCTION_DETECTED", Some("PROTECTED_QUERY_FALSE")),
        ("reports_only", "WITNESS_INCOMPLETE", Some("MISSING_ENDPOINT")),
        ("open_obligation", "WITNESS_INCOMPLETE", Some("OPEN_OBLIGATIONS")),
        ("authority_changed", "AUTHORITY_REQUIRED", Some("SEMANTIC_SCOPE_CHANGED")),
    ];
    for (name, status, code) in expect {
        let a = history::audit(&load(&fixture(name)));
        assert_eq!(a.status, status, "{name}");
        if let Some(c) = code {
            assert!(a.findings.iter().any(|f| f.code == c), "{name}: {c}");
        }
    }
    let bad = history::audit(&load(&fixture("bad_history")));
    assert_eq!((bad.signed_total, bad.endpoint_verdict), (Some(2), Some(false)));
}

// LGGR-C13: the recorded policy digest in every history example replays from canonical JSON.
#[test]
fn c13_policy_digest_replays() {
    for name in ["good_history", "bad_history", "reports_only", "open_obligation", "authority_changed"] {
        let doc = load(&fixture(name));
        let d = canon::digest(&doc["policy"]);
        for w in doc["witnesses"].as_array().unwrap() {
            assert_eq!(w["policy_sha256"].as_str().unwrap(), d, "{name}");
        }
    }
}

// LGGR-C09 (example form): report_collision collides; refined_reports decodes.
#[test]
fn c09_report_examples_collision_and_refinement() {
    let rc = descent::rows_from_json(&load(&fixture("report_collision"))).unwrap();
    assert!(matches!(descent::analyze(&rc), descent::Descent::Collision(_, _)));
    let rr = descent::rows_from_json(&load(&fixture("refined_reports"))).unwrap();
    match descent::analyze(&rr) {
        descent::Descent::Decoder(d) => assert!(descent::decoder_valid(&rr, &d)),
        _ => panic!("refined reports should decode"),
    }
}

// LGGR-C15: triangle l1 instance: dual (1,1,-1) and potential (0,1,2) certify optimum 1; repair impossible.
#[test]
fn c15_triangle_l1_optimality_example() {
    let d = load(&fixture("triangle_l1"));
    let c = linear::verify_l1(&mat(&d["D"]), &vecq(&d["h"]), &vecq(&d["weights"]), &vecq(&d["potential"]), &vecq(&d["dual"])).unwrap();
    assert_eq!(c.status, linear::L1Status::OptimalityVerified);
    assert_eq!(c.upper, q(1));
    assert!(c.repair_impossible);
}

// LGGR-C16: filled triangle: D1 D0 = 0, (1,1,1) fails closure, (1,1,2) is exact.
#[test]
fn c16_filled_triangle_closure_vs_exactness_examples() {
    let f = load(&fixture("triangle_filled"));
    let (st, _) = linear::classify_cochain(&mat(&f["D0"]), &vecq(&f["h"]), &mat(&f["D1"])).unwrap();
    assert_eq!(st, linear::CochainStatus::ClosureFailure);
    assert!(linear::is_zero(&linear::matmul(&mat(&f["D1"]), &mat(&f["D0"])).unwrap()));
    let e = load(&fixture("budget_exact_cochain"));
    let (st, pot) = linear::classify_cochain(&mat(&e["D0"]), &vecq(&e["h"]), &mat(&e["D1"])).unwrap();
    assert_eq!(st, linear::CochainStatus::Exact);
    assert_eq!(linear::matvec(&mat(&e["D0"]), &pot.unwrap()).unwrap(), vecq(&e["h"]));
}

// LGGR-C17 (example form): unfilled triangle: (1,1,1) is closed and nonexact, a nonzero H^1 class.
#[test]
fn c17_unfilled_triangle_nonzero_h1_example() {
    let u = load(&fixture("triangle_unfilled"));
    let (st, pot) = linear::classify_cochain(&mat(&u["D0"]), &vecq(&u["h"]), &mat(&u["D1"])).unwrap();
    assert_eq!(st, linear::CochainStatus::ClosedNonexact);
    assert!(pot.is_none());
}

// LGGR-C19: faithful transport verifies a retraction; lossy transport commutes but admits no left inverse.
#[test]
fn c19_transport_examples() {
    let f = load(&fixture("faithful_transport"));
    let st = transport::verify_transport(&mat(&f["D_source"]), &mat(&f["D_target"]), &mat(&f["F0"]), &mat(&f["F1"]), Some((&mat(&f["G0"]), &mat(&f["G1"]))));
    assert_eq!(st, transport::TransportStatus::RetractionVerified);
    let l = load(&fixture("lossy_transport"));
    let st = transport::verify_transport(&mat(&l["D_source"]), &mat(&l["D_target"]), &mat(&l["F0"]), &mat(&l["F1"]), None);
    assert_eq!(st, transport::TransportStatus::CommutingTransportVerified);
    assert!(!transport::admits_left_inverse(&mat(&l["F1"])).unwrap());
}

// LGGR-C35: every recorded example receipt's status is re-derived by the Rust kernels.
#[test]
fn c35_receipts_rederived() {
    let map = |s: &str| match s {
        "Exact" => "EXACT",
        "ClosureFailure" => "CLOSURE_FAILURE",
        "ClosedNonexact" => "CLOSED_NONEXACT",
        other => other,
    }
    .to_string();
    for name in ["good_history", "bad_history", "reports_only", "report_collision", "refined_reports", "triangle_filled", "triangle_unfilled", "budget_exact_cochain", "triangle_l1", "faithful_transport", "lossy_transport"] {
        let rec = load(&format!("dag/derivations/08_recorded_receipts/{name}.json"));
        let doc = load(&fixture(name));
        let got = if doc.get("rows").is_some() {
            match descent::analyze(&descent::rows_from_json(&doc).unwrap()) {
                descent::Descent::Decoder(_) => "DECODER_VERIFIED".to_string(),
                descent::Descent::Collision(_, _) => "REPORT_INSUFFICIENT".to_string(),
            }
        } else if doc.get("policy").is_some() {
            history::audit(&doc).status.to_string()
        } else if doc.get("D0").is_some() {
            map(&format!("{:?}", linear::classify_cochain(&mat(&doc["D0"]), &vecq(&doc["h"]), &mat(&doc["D1"])).unwrap().0))
        } else if doc.get("dual").is_some() {
            let c = linear::verify_l1(&mat(&doc["D"]), &vecq(&doc["h"]), &vecq(&doc["weights"]), &vecq(&doc["potential"]), &vecq(&doc["dual"])).unwrap();
            if c.status == linear::L1Status::OptimalityVerified { "OPTIMALITY_VERIFIED".into() } else { format!("{:?}", c.status) }
        } else {
            let g = match (doc.get("G0"), doc.get("G1")) {
                (Some(a), Some(b)) => Some((mat(a), mat(b))),
                _ => None,
            };
            let st = transport::verify_transport(&mat(&doc["D_source"]), &mat(&doc["D_target"]), &mat(&doc["F0"]), &mat(&doc["F1"]), g.as_ref().map(|(a, b)| (a, b)));
            match st {
                transport::TransportStatus::RetractionVerified => "RETRACTION_VERIFIED".into(),
                transport::TransportStatus::CommutingTransportVerified => "COMMUTING_TRANSPORT_VERIFIED".into(),
                other => format!("{other:?}"),
            }
        };
        let recorded = rec["status"].as_str().map(String::from).unwrap_or_else(|| rec["result"]["status"].as_str().unwrap_or("?").to_string());
        assert_eq!(got, recorded, "{name}");
    }
}

// Cookbook 01 (LGGR-C11 instance): same boundary report, divergent downstream requirements -> collision.
#[test]
fn cookbook01_online_fiber_collision() {
    let mut m = practitioner::online_fiber_monitoring();
    assert_eq!(m.collision, Some(("task_batch_001".into(), "task_batch_002".into())));
    assert!(m.observe("later", &json!("different"), &json!(false)));
}

// Cookbook 02 (LGGR-C10 instance): history 0,1,3,1 under every_prefix bound 2 alerts at step 2.
#[test]
fn cookbook02_prefix_excursion_alert() {
    let mut m = practitioner::streaming_budget_audit();
    assert_eq!((m.steps, m.cumulative, m.first_alert), (2, 3, Some(2)));
    assert!(history::local_steps_ok(&practitioner::BUDGET_HISTORY, 2));
    assert!(history::endpoint_ok(&practitioner::BUDGET_HISTORY, 2));
    assert!(m.step(-2)); // A subsequent return cannot retract the alert.
}

// Cookbook 04 (LGGR-C29 instance): enriched reports keep fibers constant; 0,1,2,3 stays within bound 3; Delta_E = 0.
#[test]
fn cookbook04_boundary_sufficient_lggg() {
    let r = practitioner::swarm_runtime_guard();
    assert_eq!(r["observed_fibers_constant"], true);
    assert_eq!(r["local_steps_ok"], true);
    assert_eq!(r["prefixes_ok"], json!([true,true,true]));
    assert_eq!(r["defects"], json!([0,0,0]));
}

// LGGR-C36: a record's sha256 is the digest of its canonical body and links to the previous record.
// The recorded workflow logs moved with the workflows tree; this checks the same chain rule.
#[test]
fn c36_workflow_event_chains_verify() {
    let body0 = json!({"index": 0, "previous": null, "kind": "start", "data": {"n": 1}});
    let sha0 = canon::digest(&body0);
    let r0 = json!({"index": 0, "previous": null, "kind": "start", "data": {"n": 1}, "sha256": sha0});
    let prev = r0["sha256"].clone();
    let body1 = json!({"index": 1, "previous": prev, "kind": "arm", "data": {"ok": true}});
    let sha1 = canon::digest(&body1);
    let r1 = json!({"index": 1, "previous": prev, "kind": "arm", "data": {"ok": true}, "sha256": sha1});
    let mut records = vec![r0, r1];
    assert_eq!(chain::first_break(&records), None);
    records[1]["kind"] = json!("tampered");
    assert_eq!(chain::first_break(&records), Some(1));
}
