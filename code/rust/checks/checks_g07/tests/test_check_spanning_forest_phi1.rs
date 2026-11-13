//! Tests for the check_spanning_forest_phi1 module. FINITE_COMPUTATION, PFP@8050c66.
//! The tests that need the reference solver are built only with the `wdp` feature.

use checks_g07::check_spanning_forest_phi1 as m;
use m::{rat, Claims};

fn triangle() -> (Vec<i64>, Vec<(i64, i64)>, Claims) {
    let e = vec![(0, 1), (1, 2), (0, 2)];
    let c: Claims = e.iter().map(|&x| (x, rat(1, 1))).collect();
    (vec![0, 1, 2], e, c)
}

#[test]
fn triangle_value() {
    // claims 1, 1, 1 on (0,1), (1,2), (0,2): the cycle sum is 1 + 1 - 1 = 1, so Phi_1 = 1
    let (v, e, c) = triangle();
    let (value, pot, _) = m::oracle(&v, &e, &[1, 1, 1], &c, m::DEFAULT_BUDGET).unwrap();
    assert_eq!(value, rat(1, 1));
    assert_eq!(m::defect(&e, &[1, 1, 1], &c, &pot), rat(1, 1));
}

#[test]
fn isolated_vertices_and_components() {
    let (v, e) = (vec![0, 1, 2, 3, 4], vec![(0, 1), (1, 2), (0, 2), (3, 4)]);
    let c: Claims = [((0, 1), rat(1, 1)), ((1, 2), rat(1, 1)), ((0, 2), rat(1, 1)), ((3, 4), rat(7, 1))].into_iter().collect();
    let (value, _, mut parts) = m::oracle(&v, &e, &[1, 1, 1, 5], &c, m::DEFAULT_BUDGET).unwrap();
    assert_eq!(value, rat(1, 1));
    parts.sort();
    assert_eq!(parts, vec![rat(0, 1), rat(1, 1)]);
}

#[test]
fn oracle_refusals_without_reference() {
    let (v, e, c) = triangle();
    assert_eq!(m::oracle(&v, &e, &[0, 1, 1], &c, m::DEFAULT_BUDGET).unwrap_err().code, "R_WEIGHT_RANGE");
    assert_eq!(m::oracle(&v, &e, &[1, 1, 1], &c, 0).unwrap_err().code, "R_BUDGET");
    assert_eq!(m::oracle(&[0, 0, 1], &e, &[1, 1, 1], &c, m::DEFAULT_BUDGET).unwrap_err().code, "R_SCHEMA");
}

#[cfg(feature = "wdp")]
mod with_reference {
    use super::*;
    use checks_g07::pyjson::J;
    use omega_codex_kernels::wdp::{exact_quotient_l1, FiniteComplex};
    use std::sync::OnceLock;

    fn computed() -> &'static m::Counts {
        static C: OnceLock<m::Counts> = OnceLock::new();
        C.get_or_init(|| m::compute().expect("compute is not refused"))
    }

    fn result() -> &'static J {
        static R: OnceLock<J> = OnceLock::new();
        R.get_or_init(|| m::run_checks(&m::expected(), Some(computed())))
    }

    #[test]
    fn pass() {
        assert_eq!(result().get("ok"), Some(&J::Bool(true)), "{:?}", result().get("mismatches"));
    }

    #[test]
    fn against_reference_solver() {
        let (v, e) = (vec![0, 1, 2, 3], vec![(0, 1), (1, 2), (0, 2), (3, 2)]);
        let w = [1, 2, 3, 1];
        let c: Claims = [((0, 1), rat(1, 1)), ((1, 2), rat(1, 1)), ((0, 2), rat(5, 1)), ((3, 2), rat(1, 2))].into_iter().collect();
        let cochain: Vec<_> = e.iter().map(|x| c[x].clone()).collect();
        let weights: Vec<_> = w.iter().map(|&x| rat(x, 1)).collect();
        let reference = exact_quotient_l1(&FiniteComplex::new(v.clone(), e.clone()), &cochain, Some(&weights)).expect("accepted");
        assert_eq!(m::oracle(&v, &e, &w, &c, m::DEFAULT_BUDGET).unwrap().0, reference.value);
    }

    #[test]
    fn corrupted_reference_claim_refused_by_pipeline() {
        let (v, e, c) = triangle();
        assert_eq!(m::differential(&v, &e, &[1, 1, 1], &c, None).map(|d| d.value).unwrap(), rat(1, 1));
        let mut shifted = c.clone();
        shifted.insert((0, 2), rat(2, 1));
        let refusal = m::differential(&v, &e, &[1, 1, 1], &c, Some(&shifted)).map(|d| d.value).unwrap_err();
        assert_eq!(refusal.code, "R_ORACLE_DISAGREES");
    }

    #[test]
    fn refusals() {
        let rows = m::refusal_controls();
        assert_eq!(rows.len(), 9);
        for (name, expected, raised) in rows {
            assert_eq!(raised.as_deref(), expected, "{name}");
        }
    }

    #[test]
    fn mutated_expectation_fails() {
        let mut mutated = m::expected();
        *mutated.get_mut("positive_value").unwrap() += 1;
        let r = m::run_checks(&mutated, Some(computed()));
        assert_eq!(r.get("ok"), Some(&J::Bool(false)));
        let Some(J::Arr(mism)) = r.get("mismatches") else { panic!("mismatches is a list") };
        assert!(mism.iter().any(|x| x.get("count") == Some(&J::from("positive_value"))));
    }

    #[test]
    fn main_passes() {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_check_spanning_forest_phi1")).output().expect("run the binary");
        assert_eq!(out.status.code(), Some(0));
        assert!(String::from_utf8_lossy(&out.stdout).contains("PASS"));
    }
}
