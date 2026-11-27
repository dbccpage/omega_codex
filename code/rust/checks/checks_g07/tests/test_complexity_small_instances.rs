//! Tests for the check_complexity_small_instances module (exact small-instance checks).

use checks_g07::check_complexity_small_instances as m;
use m::pyrandom::PyRandom;
use std::process::Command;

#[test]
fn script_passes() {
    let out = Command::new(env!("CARGO_BIN_EXE_check_complexity_small_instances")).output().expect("run the binary");
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    assert_eq!(out.status.code(), Some(0), "{stdout}{}", String::from_utf8_lossy(&out.stderr));
    let lines: Vec<&str> = stdout.lines().filter(|l| !l.trim().is_empty()).collect();
    assert_eq!(lines.len(), 9, "{stdout}");
    assert!(lines.iter().all(|l| l.starts_with("PASS ")), "{stdout}");
}

#[test]
fn fixtures() {
    let tri = [(0, 1), (1, 2), (0, 2)];
    let mut k4 = Vec::new();
    for u in 0..4 {
        for v in (u + 1)..4 {
            k4.push((u, v));
        }
    }
    assert_eq!(m::max_cut(3, &tri), 2);
    assert_eq!(m::frustration_index(3, &tri, &[1, 1, 1]), 1);
    assert_eq!(m::max_cut(4, &k4), 4);
    assert_eq!(m::frustration_index(4, &k4, &[1; 6]), 2);
    assert!(m::tag_exists(4, &[(0, 1), (1, 2), (2, 3), (0, 3)], 1));
    assert_eq!(m::sign_sum(3, &[vec![0, 1, 2]]), 6);
}

fn phi1_fixtures_hold(phi1: &dyn Fn(usize, &[m::Edge], &[i64]) -> (i64, i64)) -> bool {
    let tri = [(0, 1), (1, 2), (0, 2)];
    let sq = [(0, 1), (1, 2), (2, 3), (0, 3)];
    // c = (1, 1, 1) on the oriented triangle: dual 1 from y = (1, 1, -1), and no potential
    // makes all three edges exact, so the primal optimum is 1.
    // c = (1, 1, 2) = d0 g with g = (0, 1, 2) is exact: both values are 0.
    // the 4-cycle with net circulation 4: primal 4 = dual 4.
    phi1(3, &tri, &[1, 1, 1]) == (1, 1) && phi1(3, &tri, &[1, 1, 2]) == (0, 0) && phi1(4, &sq, &[1, 1, 1, -1]) == (4, 4)
}

#[test]
fn phi1_fixtures() {
    assert!(phi1_fixtures_hold(&m::integer_phi1_and_dual));
}

#[test]
fn broken_phi1_is_detected() {
    assert!(!phi1_fixtures_hold(&|_, _, _| (0, 0)));
}

/// The Python test asserted that the script's source text contained the parity line. Here
/// the check is run with a wrong parity (constant 0, and the parity of the first entry)
/// and must fail, and the inversion parity is checked on decided permutations.
#[test]
fn sn_check_detects_wrong_parity() {
    assert!(m::check_sn_characters());
    assert!(!m::check_sn_characters_with(&|_| 0));
    assert!(!m::check_sn_characters_with(&|p| p[0] % 2));
    assert_eq!(m::inversion_parity(&[0, 1, 2]), 0);
    assert_eq!(m::inversion_parity(&[1, 0, 2]), 1);
    assert_eq!(m::inversion_parity(&[1, 2, 0]), 0);
    assert_eq!(m::inversion_parity(&[2, 1, 0]), 1);
}

#[test]
fn broken_balance_is_detected() {
    assert!(m::check_balance_by_chords(&mut PyRandom::new(m::SEED)));
    assert!(!m::check_balance_by_chords_with(&mut PyRandom::new(m::SEED), &|_, _, _| 0));
}

#[test]
fn broken_frustration_is_detected() {
    assert!(m::check_frustration_maxcut(&mut PyRandom::new(m::SEED)));
    let broken = |n: usize, e: &[m::Edge], neg: &[u8]| m::frustration_index(n, e, neg) + usize::from(!e.is_empty());
    assert!(!m::check_frustration_maxcut_with(&mut PyRandom::new(m::SEED), &broken));
}

#[test]
fn broken_cnf_is_detected() {
    assert!(m::check_sign_sum_reduction(&mut PyRandom::new(m::SEED)));
    let drop_unit = |n: usize, monos: &[m::Monomial]| {
        let (nv, mut cl) = m::cnf_for_zero_set(n, monos);
        if !monos.is_empty() {
            cl.pop();
        }
        (nv, cl)
    };
    assert!(!m::check_sign_sum_reduction_with(&mut PyRandom::new(m::SEED), &drop_unit));
}

#[test]
fn broken_bipartite_test_is_detected() {
    assert!(m::check_tags(&mut PyRandom::new(m::SEED)));
    assert!(!m::check_tags_with(&mut PyRandom::new(m::SEED), &|_, _| true));
}
