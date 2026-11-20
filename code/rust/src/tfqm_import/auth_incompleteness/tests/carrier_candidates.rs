//! Port of the six-case carrier-candidate corpus (original/code/tests/
//! test_computability_carrier_candidates.ps1), as the retired Python suite had it: the recovered
//! record passes non-strict, and each of five premature-promotion or malformed-record mutations
//! is refused.
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use tfqm_auth_incompleteness::carrier_candidates as cc;
use tfqm_auth_incompleteness::replay_packet::map_path;

type Mutation = (Box<dyn Fn(&mut Value)>, &'static str);

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..").canonicalize().unwrap()
}

fn record() -> Value {
    serde_json::from_slice(&std::fs::read(repo().join(map_path(cc::RECORD_RELATIVE))).unwrap()).unwrap()
}

fn all(_: &str) -> bool {
    true
}

#[test]
fn case_1_recovered_record_passes_nonstrict() {
    let r = repo();
    let report = cc::validate_record(&record(), &cc::default_exists(&r), false).unwrap();
    let mut ids = cc::REQUIRED_IDS.to_vec();
    ids.sort();
    assert_eq!(report["candidates"], json!(ids));
    assert!(report["scaffold_ceiling_check"].as_str().unwrap().starts_with("not_rerunnable"));
}

#[test]
fn unresolved_evidence_is_exactly_the_unrecovered_sources() {
    let r = repo();
    let report = cc::validate_record(&record(), &cc::default_exists(&r), false).unwrap();
    let unresolved = report["unresolved_evidence"].as_array().unwrap();
    assert!(!unresolved.is_empty(), "expected PO-022/PO-023 and lakefile evidence to be unrecovered");
    for p in unresolved {
        let p = p.as_str().unwrap();
        assert!(
            p.starts_with("lean4/")
                // The PO-022 and PO-023 sources; the folder lost its 002_ prefix after recovery.
                || p.contains("projection_obstruction/")
                || p.ends_with("proof_program.md")
                || p.ends_with("computability_lift_admission.md"),
            "{p}"
        );
    }
}

#[test]
fn strict_mode_refuses_unrecovered_evidence() {
    let r = repo();
    let e = cc::validate_record(&record(), &cc::default_exists(&r), true).unwrap_err();
    assert!(e.0.contains("evidence is absent"), "{e}");
}

#[test]
fn all_evidence_resolves_when_everything_exists() {
    let report = cc::validate_record(&record(), &all, true).unwrap();
    assert_eq!(report["unresolved_evidence"], json!([]));
}

#[test]
fn cases_2_to_6_mutations_are_refused() {
    let cases = cc::mutation_cases(&record());
    assert_eq!(cases.len(), 5);
    for (label, mutated, needle) in cases {
        let e = cc::validate_record(&mutated, &all, true).unwrap_err();
        assert!(e.0.contains(needle), "{label}: {e}");
    }
}

#[test]
fn record_is_globally_open_and_selects_nothing() {
    let r = record();
    assert_eq!(r["admission_status"], "open");
    for c in r["candidates"].as_array().unwrap() {
        assert_eq!(c["selected"], false);
        assert!(["open", "partial"].contains(&c["admission_status"].as_str().unwrap()));
    }
}

#[test]
fn direct_machine_candidate_ceilings() {
    let r = record();
    let direct = r["candidates"].as_array().unwrap().iter().find(|c| c["id"] == "AIT-DTM0").unwrap();
    for field in ["universality", "extensionality", "nontriviality", "effective_reduction"] {
        assert_eq!(direct["fields"][field]["status"], "open", "{field}");
    }
}

#[test]
fn header_and_inventory_refusals() {
    let cases: Vec<Mutation> = vec![
        (Box::new(|r| { r.as_object_mut().unwrap().remove("schema_version"); }), "invalid top-level field set"),
        (Box::new(|r| { let v = r.as_object_mut().unwrap().remove("schema_version").unwrap(); r["extra"] = v; }), "missing required top-level field schema_version"),
        (Box::new(|r| r["schema_version"] = json!("x")), "schema version is not supported"),
        (Box::new(|r| r["authority_effect"] = json!("Promote")), "authority effect must be None"),
        (Box::new(|r| r["admission_status"] = json!("closed")), "must remain globally open"),
        (Box::new(|r| { r["required_admission_fields"].as_array_mut().unwrap().pop(); }), "exactly eight admission fields"),
        (Box::new(|r| r["required_admission_fields"][1] = r["required_admission_fields"][0].clone()), "admission fields must be unique"),
        (Box::new(|r| r["candidates"][1]["id"] = r["candidates"][0]["id"].clone()), "candidate identifiers must be unique"),
        (Box::new(|r| r["candidates"][1]["id"] = json!("PO-999")), "do not match the declared inventory"),
        (Box::new(|r| r["candidates"][0]["admission_status"] = json!("rejected")), "invalid admission status"),
        (Box::new(|r| r["candidates"][0]["fields"]["universality"]["status"] = json!("done")), "has an invalid status"),
        (Box::new(|r| r["candidates"][0]["fields"]["universality"]["ceiling"] = json!(" ")), "lacks a ceiling"),
        (Box::new(|r| r["candidates"][0]["fields"]["universality"]["evidence"] = json!([])), "lacks evidence"),
        (Box::new(|r| r["candidates"][0]["fields"]["universality"]["evidence"] = json!(["/abs.lean"])), "unsafe evidence path"),
        (Box::new(|r| { let f = r["candidates"][0]["fields"].as_object_mut().unwrap(); let v = f.remove("universality").unwrap(); f.insert("other".into(), v); }), "is missing field universality"),
        (Box::new(|r| r["candidates"][0]["fields"]["universality"]["status"] = json!("partial")), "direct universality ceiling expected 'open' but got 'partial'"),
        (Box::new(|r| r["candidates"][0]["admission_status"] = json!("open")), "direct candidate status expected 'partial' but got 'open'"),
    ];
    let base = record();
    assert_eq!(base["candidates"][0]["id"], "AIT-DTM0");
    for (mutate, needle) in cases {
        let mut r = base.clone();
        mutate(&mut r);
        let e = cc::validate_record(&r, &all, true).unwrap_err();
        assert!(e.0.contains(needle), "{needle}: {e}");
    }
    // A closed field with a closure basis is accepted, and the closure-basis rule applies to any field.
    let mut r = base.clone();
    r["candidates"][1]["fields"]["replay_closure"]["status"] = json!("closed");
    r["candidates"][1]["fields"]["replay_closure"]["closure_basis"] = json!("kernel receipt");
    assert!(cc::validate_record(&r, &all, true).is_ok());
}
