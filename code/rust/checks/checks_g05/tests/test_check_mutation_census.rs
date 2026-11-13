#![cfg(all(feature = "x_g08", feature = "grp_d"))]
//! The mutation census (`checks_g08::mutation_census`) run on `check_claim_scope_receipts`.
//!
//! This is what is left to port of tests/test_check_mutation_census.py for this crate.
//! The census of the census itself (toy targets, inexact injections, the hollow checker,
//! the probe battery shapes, one injection per census code) is tested where the census
//! lives, in checks_g08/tests/checks_without_python_tests.rs. That crate cannot link the
//! checks of other crates, so the wave D target owned here, the claim-scope check, is
//! censused from this side (the Python `test_wave_d_census_passes`).
//!
//! Dropped, Python-specific: `test_traced_call_restores_outer_profiler` (sys.setprofile)
//! and the injections that returned literal codes (CENSUS_CODE_NOT_FROM_SCRIPT). In the
//! Rust census an injection is a payload and cannot return codes, so that refusal code no
//! longer exists.

use checks_g05::claim_scope_receipts as claim;
use checks_g05::jsonw::{self, Opts};
use checks_g05::jsonx;
use checks_g08::mutation_census as census;
use checks_g08::pyjson::J as CJ;

/// A value of this crate's JSON type as the census crate's JSON type.
fn to_census(v: &jsonw::J) -> CJ {
    CJ::parse(&jsonw::dumps(v, Opts { ensure_ascii: false, ..Opts::default() })).expect("valid JSON text")
}

fn claim_scope_target() -> census::Target {
    let injections = claim::injections()
        .into_iter()
        .map(|i| census::Injection::new(i.code, i.name, to_census(&i.payload)))
        .collect();
    census::Target {
        name: "check_claim_scope_receipts".into(),
        registry: Some(claim::REFUSAL_CODES.iter().map(|c| c.to_string()).collect()),
        entry: Box::new(|payload: &CJ| Ok(claim::census_entry(&jsonx::parse(&payload.dumps(None, false))?))),
        injections: Some(injections),
        probe: Some(census::Probe {
            positive: to_census(&claim::probe_positive().expect("current DAG")),
            codes: claim::PROBE_CODES.iter().map(|(k, v)| (k.to_string(), v.to_string())).collect(),
        }),
    }
}

#[test]
fn claim_scope_census_passes() {
    let report = census::run_census(&[claim_scope_target()]);
    assert_eq!(census::codes(&report), Vec::<String>::new(), "{}", report.dumps(Some(1), false));
    let row = &report["targets"][0];
    assert_eq!(row["script"].as_str(), Some("check_claim_scope_receipts"));
    // every declared code is covered by an injection refused with exactly that code
    let covered = row["covered"].as_obj().expect("covered map");
    assert_eq!(covered.len(), claim::REFUSAL_CODES.len());
    assert_eq!(row["inexact"].as_arr().map(|a| a.len()), Some(0));
    // the anti-hollow battery ran: seven probes derived from the current DAG
    let battery = row["probe_battery"].as_arr().expect("probe battery rows");
    assert_eq!(battery.len(), 7);
    for probe in battery {
        assert!(probe["codes"].as_arr().is_some_and(|c| !c.is_empty()), "{}", probe.dumps(None, false));
    }
}

#[test]
fn census_refuses_a_claim_scope_target_that_lost_an_injection() {
    let mut target = claim_scope_target();
    target.probe = None;
    target.injections.as_mut().unwrap().retain(|i| i.code.as_deref() != Some("RECEIPT_MISSING"));
    assert_eq!(census::codes(&census::run_census(&[target])), ["CENSUS_UNCOVERED_CODE"]);
}

#[test]
fn census_refuses_a_wrong_reason_on_the_claim_scope_target() {
    let mut target = claim_scope_target();
    target.probe = None;
    // the empty object is MALFORMED_DAG, not NO_CLAIMS_EXTRACTED
    target.injections.as_mut().unwrap().push(census::Injection::new("NO_CLAIMS_EXTRACTED", "mislabelled", CJ::Obj(Vec::new())));
    assert_eq!(census::codes(&census::run_census(&[target])), ["CENSUS_WRONG_REASON"]);
}

#[test]
fn inventory_lists_this_check_among_registry_declarations() {
    let inv = census::inventory();
    let has = |key: &str, path: &str| inv[key].as_arr().is_some_and(|a| a.iter().any(|p| p.as_str() == Some(path)));
    assert!(has("declaring_refusal_codes", "code/rust/checks/checks_g05/src/claim_scope_receipts.rs"));
    assert!(has("check_binaries", "code/rust/checks/checks_g05/src/bin/check_claim_scope_receipts.rs"));
}
