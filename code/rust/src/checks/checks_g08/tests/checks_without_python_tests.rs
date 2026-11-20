//! Tests for the checks of this group that had no test file of their own: the two
//! finite-to-continuum checks, the mutation census, and the M5 paper generator.
use checks_g08::ftc_interval_calculus as calc;
use checks_g08::ftc_neville as neville;
use checks_g08::m5_papers;
use checks_g08::mutation_census as census;
use checks_g08::pyjson::J;
use codex_check_common::repo_path;

#[test]
fn interval_calculus_passes_and_a_changed_expectation_is_reported() {
    let res = calc::run_checks(&calc::expected()).unwrap();
    assert_eq!(res["ok"], J::Bool(true), "{:?}", res["mismatches"]);
    assert_eq!(res["host_status"].as_str(), Some("HOST_VALUE"));
    assert_eq!(res["host_values"].as_obj().unwrap().len(), 4);
    let mut wrong = calc::expected();
    wrong.insert("pi_pairs_meeting".into(), J::from(54));
    let res = calc::run_checks(&wrong).unwrap();
    assert_eq!(res["ok"], J::Bool(false));
    assert_eq!(res["mismatches"][0]["count"].as_str(), Some("pi_pairs_meeting"));
}

#[test]
fn neville_passes_and_a_changed_expectation_is_reported() {
    let res = neville::run_checks(&neville::expected()).unwrap();
    assert_eq!(res["ok"], J::Bool(true), "{:?}", res["mismatches"]);
    assert_eq!(res["extraction_status"].as_str(), Some(neville::STATUS));
    let mut wrong = neville::expected();
    wrong.insert("refused_claims".into(), J::from(20));
    assert_eq!(neville::run_checks(&wrong).unwrap()["ok"], J::Bool(false));
}

#[test]
fn check_binaries_print_pass() {
    for exe in [env!("CARGO_BIN_EXE_check_ftc_interval_calculus"), env!("CARGO_BIN_EXE_check_ftc_neville_extrapolation")] {
        let out = std::process::Command::new(exe).output().unwrap();
        assert_eq!(out.status.code(), Some(0), "{exe}");
        assert!(String::from_utf8_lossy(&out.stdout).trim_end().ends_with("PASS"), "{exe}");
    }
}

fn spec(text: &str) -> J {
    J::parse(text).unwrap()
}

#[test]
fn census_toy_positive_passes() {
    assert_eq!(census::toy_census(&spec("{}")).unwrap(), Vec::<String>::new());
}

#[test]
fn census_inexact_injection_covers_only_when_marked() {
    let marked = r#"{"injections": [{"code": "A", "name": "e", "payload": "both", "exact": false},
                                    {"code": "B", "name": "v", "payload": {"verified": true}}]}"#;
    assert_eq!(census::toy_census(&spec(marked)).unwrap(), Vec::<String>::new());
    let unmarked = marked.replace(", \"exact\": false", "");
    assert_eq!(census::toy_census(&spec(&unmarked)).unwrap(), ["CENSUS_UNCOVERED_CODE", "CENSUS_WRONG_REASON"]);
}

#[test]
fn census_refuses_a_checker_that_accepts_everything() {
    // No injection can supply a code itself, so nothing is covered and the battery fails too.
    assert_eq!(
        census::toy_census(&spec(r#"{"checker": "accepts_everything"}"#)).unwrap(),
        ["CENSUS_HOLLOW_CHECKER", "CENSUS_UNCOVERED_CODE", "CENSUS_WRONG_REASON"]
    );
}

#[test]
fn census_battery_lists_become_true_and_identical_probe_is_marked() {
    let codes = vec![("empty".to_string(), "A".to_string()), ("verdict".to_string(), "B".to_string())];
    let battery = census::probe_battery(&spec(r#"{"rows": [1]}"#), &codes).unwrap();
    let payload = |pid: &str| battery.iter().find(|(p, _, _)| p == pid).unwrap().1.clone();
    assert_eq!(payload("flags_for_data"), spec(r#"{"rows": true}"#));
    assert_eq!(payload("lists_emptied"), spec(r#"{"rows": []}"#));
    let rows = census::probe_battery(&spec(r#"{"a": null}"#), &codes).unwrap();
    let marked: Vec<&str> =
        rows.iter().filter(|(_, _, exp)| exp == census::PROBE_INAPPLICABLE).map(|(p, _, _)| p.as_str()).collect();
    assert_eq!(marked, ["lists_emptied"]);
}

#[test]
fn census_injections_are_exact_and_the_self_census_passes() {
    let target = census::self_target();
    for inj in target.injections.as_ref().unwrap() {
        let got = (target.entry)(&inj.payload).unwrap();
        assert_eq!(got, [inj.code.clone().unwrap()], "{}", inj.name);
    }
    let report = census::run_census(&[target]);
    assert_eq!(report["refusals"], J::Arr(Vec::new()));
    let covered: Vec<&str> = report["targets"][0]["covered"].as_obj().unwrap().iter().map(|(k, _)| k.as_str()).collect();
    assert_eq!(covered.len(), census::REFUSAL_CODES.len());
}

#[test]
fn census_binary_passes_on_itself_and_refuses_an_unknown_target() {
    let exe = env!("CARGO_BIN_EXE_check_mutation_census");
    let out = std::process::Command::new(exe).output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&out.stdout).trim_end().ends_with("PASS"));
    let out = std::process::Command::new(exe).arg("no_such_check").output().unwrap();
    assert_eq!(out.status.code(), Some(1));
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("CENSUS_NO_REGISTRY") && text.trim_end().ends_with("REFUSED"));
}

#[test]
fn inventory_lists_this_crates_registry_and_check_binaries() {
    let inv = census::inventory();
    let has = |key: &str, rel: &str| inv[key].as_arr().unwrap().iter().any(|v| v.as_str() == Some(rel));
    assert!(has("declaring_refusal_codes", "code/rust/src/checks/checks_g08/src/mutation_census.rs"));
    assert!(has("check_binaries", "code/rust/src/checks/checks_g08/src/bin/check_mutation_census.rs"));
}

/// The generator's output for every row is byte-identical to the paper on disk (line ends
/// aside). It writes nothing.
#[test]
fn m5_papers_on_disk_are_what_the_generator_writes() {
    let rows = m5_papers::papers();
    assert_eq!(rows.len(), 64);
    let mut differing = Vec::new();
    for row in &rows {
        let (filename, content) = m5_papers::render_paper(row);
        let path = repo_path(m5_papers::DERIVATIONS_DIR).join(&filename);
        let on_disk = std::fs::read_to_string(&path).unwrap_or_default().replace("\r\n", "\n");
        if on_disk != content {
            differing.push(filename);
        }
    }
    assert!(differing.is_empty(), "{} of 64 differ: {differing:?}", differing.len());
}
