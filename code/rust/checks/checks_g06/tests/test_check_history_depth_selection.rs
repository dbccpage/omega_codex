//! Tests for the check_history_depth_selection binary. FINITE_COMPUTATION at the stated bound.

use checks_g06::history_depth_selection as chs;
use checks_g06::pyjson::J;
use std::process::Command;
use std::sync::OnceLock;

fn result() -> &'static J {
    static RESULT: OnceLock<J> = OnceLock::new();
    RESULT.get_or_init(|| chs::run_checks(&chs::EXPECTED).expect("run_checks"))
}

fn pairs(p: &[(i64, i64)]) -> J {
    J::from(p.to_vec())
}

#[test]
fn control_forever_law_survives_and_witness_reverified() {
    let forever: chs::Law = [0; 9];
    assert!(chs::replays(&forever));
    assert_eq!(chs::run_law(&forever, 0, 3), vec![0, 1, 2, 0]);
    assert_eq!(result()["witness_reverified"], J::Bool(true));
    assert_eq!(result()["witness_found"], pairs(&[(0, 4), (1, 2), (2, 1)]));
}

#[test]
fn negative_law_outside_survivors() {
    assert!(!chs::replays(&[1; 9]));
}

#[test]
fn negative_size2_claim_refused() {
    assert_eq!(result()["subsets_succeeding_size_2"], J::Int(0));
    assert_eq!(result()["subsets_succeeding_size_1"], J::Int(0));
}

#[test]
fn negative_depth_claim_refused() {
    let (t0, _) = chs::realised_tapes(0);
    let (t1, _) = chs::realised_tapes(1);
    let tape: chs::Tape = vec![0, 1, 1, 0];
    assert!(!t0.contains(&tape));
    assert!(t1.contains(&tape));
    assert_eq!(result()["negative_refusals"], J::Int(4));
}

#[test]
fn every_count_matches_expected() {
    assert_eq!(result()["mismatches"], J::Arr(vec![]));
    assert_eq!(result()["ok"], J::Bool(true));
    for (key, value) in chs::EXPECTED {
        assert_eq!(result()[key], J::from(value), "{key}");
    }
}

#[test]
fn host_readout_is_labelled() {
    assert!(result()["host_readout_note"].as_str().unwrap().contains("HOST READOUT"));
    assert!(result().get("host_readout_classes").is_some());
}

#[test]
fn main_end_to_end() {
    let mut buf: Vec<u8> = Vec::new();
    let code = chs::main_with(&mut buf);
    let out = String::from_utf8(buf).unwrap();
    assert_eq!(code, 0);
    assert!(out.contains("PASS"));
    assert!(out.contains("FINITE_COMPUTATION"));
}

#[test]
fn binary_subprocess() {
    let p = Command::new(env!("CARGO_BIN_EXE_check_history_depth_selection")).output().expect("run the binary");
    assert_eq!(p.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&p.stdout).contains("PASS"));
}

#[test]
fn mutations_are_caught() {
    for key in ["residual_classes", "depth2_tapes", "host_readout_classes", "min_burden_record"] {
        let mut mutated = chs::EXPECTED;
        mutated.iter_mut().find(|(k, _)| *k == key).expect("key").1 += 1;
        let r = chs::run_checks(&mutated).expect("run_checks");
        assert_eq!(r["ok"], J::Bool(false), "{key}");
        let named: Vec<&str> = r["mismatches"].as_arr().unwrap().iter().map(|m| m["count"].as_str().unwrap()).collect();
        assert_eq!(named, vec![key]);
    }
}
