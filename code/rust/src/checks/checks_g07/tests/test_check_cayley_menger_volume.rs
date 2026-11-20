//! Tests for the Cayley-Menger check (former tests/test_check_cayley_menger_volume.py).
//! FINITE_COMPUTATION, PFP@8050c66.

use checks_g07::check_cayley_menger_volume as m;
use checks_g07::pyjson::{obj, J};

fn result() -> m::Report {
    m::run_checks(&m::expected(), &m::read_atlas_text().unwrap())
}

#[test]
fn pass() {
    let r = result();
    assert!(r.ok, "{:?}", r.mismatches);
}

#[test]
fn regular_values() {
    let a = m::admit_simplex(5, &m::regular()).unwrap();
    assert_eq!(a.det, m::q(-5));
    assert_eq!(a.volume_squared, m::ratio(5, 9216));
    assert_eq!(a.minors, vec![m::q(1), m::ratio(3, 4), m::ratio(1, 2), m::ratio(5, 16)]);
}

#[test]
fn two_determinant_paths() {
    let mat = m::cm_matrix(5, &m::admit_table(5, &m::regular()).unwrap());
    assert_eq!(m::det_gauss(&mat), m::det_leibniz(&mat));
    let corner = m::cm_matrix(4, &m::admit_table(4, &m::corner()).unwrap());
    assert_eq!(m::det_leibniz(&corner), m::q(8));
}

#[test]
fn atlas_fixtures() {
    let r = result();
    let want = obj(vec![("regular", J::from(-5)), ("orthogonal", J::from(-16)), ("flattened", J::from(0))]);
    assert_eq!(m::canon(r.results.get("atlas").unwrap()), m::canon(&want));
}

#[test]
fn refusals() {
    let r = result();
    assert_eq!(r.refusals.len(), 10);
    for (name, expected, raised) in &r.refusals {
        assert_eq!(raised, expected, "{name}");
    }
    let mut collapsed = m::regular();
    collapsed.insert((0, 1), m::Entry::Exact(m::q(0)));
    assert_eq!(m::admit_simplex(5, &collapsed).unwrap_err().code, "R_GRAM_NOT_POSITIVE");
    assert_eq!(m::admit_simplex(5, &m::sign_only_table()).unwrap_err().code, "R_GRAM_NOT_POSITIVE");
    assert!(m::cm_det(5, &m::sign_only_table()).unwrap() < m::q(0));
}

#[test]
fn atlas_text_without_fixture_fails() {
    let r = m::run_checks(&m::expected(), "namespace Empty");
    assert!(!r.ok);
    assert_eq!(r.mismatches[0].got, J::from("R_ATLAS_FIXTURE"));
}

#[test]
fn mutated_expectation_fails() {
    let mut e = m::expected();
    m::set_path(&mut e, &["regular", "det"], J::from("3"));
    let r = m::run_checks(&e, &m::read_atlas_text().unwrap());
    assert!(!r.ok);
    assert!(r.mismatches.iter().any(|x| x.count == "regular"));
}

#[test]
fn main_output() {
    let (text, code) = m::render(&result());
    assert_eq!(code, 0);
    assert!(text.contains("PASS"));
}
