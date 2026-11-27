//! Tests for the rational-turn Regge deficit check. FINITE_COMPUTATION, PFP@8050c66.

use checks_g06::jobj;
use checks_g06::pyjson::J;
use checks_g06::regge_rational_turn as m;
use std::sync::OnceLock;

fn result() -> &'static J {
    static RESULT: OnceLock<J> = OnceLock::new();
    RESULT.get_or_init(|| m::run_checks().unwrap())
}

fn first(payload: &J) -> m::Q {
    m::decide(payload).unwrap()[0].deficit.clone()
}

#[test]
fn pass() {
    assert_eq!(result()["ok"], J::Bool(true), "{:?}", result()["mismatches"]);
}

#[test]
fn five_and_six_triangles() {
    assert_eq!(first(&m::star(5)), m::q(1, 6));
    assert_eq!(first(&m::star(6)), m::q(0, 1));
}

#[test]
fn niven_table_derived() {
    let (derived, right) = m::derived_turns();
    assert_eq!(derived, m::ported_turns());
    assert_eq!(right, Some((m::q(0, 1), m::q(1, 4))));
}

#[test]
fn indefinite_gram_with_positive_det_refused() {
    assert_eq!(m::decide(&m::own_negative()).unwrap_err().code, "R005_INDEFINITE_GRAM");
    assert_eq!(result()["results"]["own_negative"]["gram_det"], J::from("13/1"));
}

#[test]
fn obtuse_angles_use_the_sign() {
    assert_eq!(first(&m::single_triangle(1, 1, 3, "2/3")), m::q(2, 3));
    assert_eq!(first(&m::obtuse_star()), m::q(0, 1));
    assert!(m::json_eq(&result()["results"]["obtuse"], &jobj! { "120" => "2/3", "135" => "5/8", "150" => "7/12" }));
    assert_eq!(m::decide(&m::single_triangle(1, 1, 3, "5/6")).unwrap_err().code, "R005_DEFICIT_MISMATCH");
}

#[test]
fn collinear_triangle_refused_in_decide() {
    assert_eq!(m::decide(&m::single_triangle(1, 1, 4, "1/2")).unwrap_err().code, "R005_INDEFINITE_GRAM");
}

#[test]
fn leading_minor_trap() {
    let trap = &result()["results"]["trap"];
    assert_eq!(trap["nonstrict_admits"], J::Bool(true));
    assert_eq!(trap["strict_admits"], J::Bool(false));
    assert_eq!(trap["value_on_e3"], J::Int(-1));
}

#[test]
fn refusals() {
    let rows = result()["results"]["refusals"].as_arr().unwrap();
    assert_eq!(rows.len(), 13);
    for row in rows {
        assert_eq!(row["raised"], row["expected"], "{:?}", row["name"]);
    }
    // twelve refusals, each with a code, and one accepted payload
    assert_eq!(rows.iter().filter(|r| r["expected"] != J::Null).count(), 12);
}

#[test]
fn mutated_ported_table_detected() {
    let mut turns = m::ported_turns();
    turns.insert((m::q(1, 4), 1), m::q(1, 5));
    let r = m::run_checks_with(&m::expected(), &turns).unwrap();
    assert_eq!(r["ok"], J::Bool(false));
    assert_eq!(r["mismatches"][0]["got"], J::from("R005_DEFICIT_MISMATCH"));
    assert_ne!(m::derived_turns().0, turns);
}

#[test]
fn mutated_expectation_fails() {
    let mut mutated = m::expected();
    let stars = m::field_mut(&mut mutated, "stars");
    *m::field_mut(m::field_mut(stars, "5"), "deficit") = J::from("0/1");
    assert_eq!(m::run_checks_with(&mutated, &m::ported_turns()).unwrap()["ok"], J::Bool(false));
}

#[test]
fn main_prints_pass_and_exits_zero() {
    let mut buf = Vec::new();
    let code = m::main_with(&mut buf);
    assert_eq!(code, 0);
    assert!(String::from_utf8(buf).unwrap().contains("PASS"));
}

// Payload admission paths that the script's own controls reach only in part.
#[test]
fn admission_refusals() {
    assert_eq!(m::decide(&J::Obj(vec![])).unwrap_err().code, "R_EMPTY_INPUT");
    assert_eq!(m::decide(&J::arr(vec![1i64])).unwrap_err().code, "R_EMPTY_INPUT");
    for key in ["is_flat", "HAS_x", "deficit_verified", "Verdict", "ok", "status\n"] {
        assert!(m::is_verdict_key(key), "{key:?}");
    }
    for key in ["cells", "hinge", "okay", "island", "is_a\nb"] {
        assert!(!m::is_verdict_key(key), "{key:?}");
    }
    // a malformed rational text is a schema refusal, not an inexact one
    let mut p = m::star(5);
    m::items_mut(&mut m::items_mut(m::field_mut(&mut p, "squared_lengths"))[0])[2] = J::from("01/1");
    assert_eq!(m::decide(&p).unwrap_err().code, "R_SCHEMA");
    // four cells of a five-triangle star, declared with deficit 1/3, are accepted
    let mut p = m::star(5);
    {
        let hinge = &mut m::items_mut(m::field_mut(&mut p, "hinges"))[0];
        m::items_mut(m::field_mut(hinge, "cells")).pop();
        *m::field_mut(hinge, "deficit") = J::from("1/3");
    }
    assert_eq!(m::decide(&p).unwrap()[0].deficit, m::q(1, 3));
}
