#![cfg(feature = "grp_b")]
//! Tests for `check_car_jordan_wigner` (Jordan-Wigner Clifford families for n = 1..7 and
//! the parity superselection sectors of the even two-mode algebra). FINITE_COMPUTATION
//! over Q(i).
//!
//! Ported from tests/test_car_jordan_wigner.py. The refusal count is 9, not 11: the float
//! and bool entry controls are dropped.

use checks_g05::car_jordan_wigner as cj;
use checks_g05::drop_one_imports::gauss::*;
use std::process::Command;

#[test]
fn every_case_ok_and_counts() {
    let res = cj::run_cases();
    for r in &res {
        assert!(r.ok, "{}: {}", r.case, r.detail.text());
    }
    assert_eq!(res.iter().filter(|r| r.expect == "accept").count(), 11);
    assert_eq!(res.iter().filter(|r| r.expect == "refuse").count(), 9);
}

#[test]
fn volume_squares_and_spans() {
    for n in 1..8usize {
        let d = cj::clifford_case(n).unwrap();
        assert_eq!(d.volume_square, if n % 4 == 2 || n % 4 == 3 { -1 } else { 1 }, "{n}");
        assert_eq!(d.size, 1 << (n / 2));
        assert_eq!(d.span_rank, 1 << (2 * (n / 2)));
        assert_eq!(d.chirality, n % 2 == 0);
    }
    let (gammas, metric) = cj::minkowski(1, 3).unwrap();
    assert_eq!(cj::check_volume(&gammas, &metric, -1).unwrap(), -1);
    assert!(matches!(cj::check_volume(&gammas, &metric, 1), Err(Fail::Refusal(_))));
}

#[test]
fn superselection_values() {
    let d = cj::superselection_case().unwrap();
    assert_eq!(d.algebra_dim, 8);
    assert_eq!(d.center_dim, 2);
    assert_eq!(d.blocks.iter().map(|b| (b.block_size, b.multiplicity)).collect::<Vec<_>>(), [(2, 1), (2, 1)]);
}

#[test]
fn first_failures() {
    let fam: Vec<GMat> = ["XI", "YI", "IX", "IY"].iter().map(|w| cj::pauli_word(w)).collect();
    assert_eq!(cj::first_failure(&fam, &[1; 4]).unwrap(), Some((0, 2)));
    let (gammas, metric) = cj::euclidean(6).unwrap();
    assert_eq!(cj::first_failure(&gammas, &metric).unwrap(), None);
    // swapping X and Y on the first mode keeps a Clifford family
    let mut swapped = gammas.clone();
    swapped.swap(0, 1);
    assert_eq!(cj::first_failure(&swapped, &metric).unwrap(), None);
    // a doubled generator fails at its own index pair
    assert_eq!(cj::first_failure(&[gammas[0].clone(), gammas[0].clone()], &[1, 1]).unwrap(), Some((0, 1)));
}

#[test]
fn metric_sign_matters() {
    let (gammas, _) = cj::euclidean(4).unwrap();
    assert_eq!(cj::first_failure(&gammas, &[1, -1, 1, 1]).unwrap(), Some((1, 1)));
    assert!(matches!(cj::first_failure(&gammas, &[1, 2, 1, 1]), Err(Fail::Refusal(_))));
    assert!(matches!(cj::first_failure(&gammas, &[1, 1, 1]), Err(Fail::Refusal(_))));
}

#[test]
fn rank_realification() {
    // (1, i) and (i, -1) are dependent over Q(i) though independent over Q
    let v = vec![g(1, 0), g(0, 1)];
    let w = vec![g(0, 1), g(-1, 0)];
    assert_eq!(rank_q_i(&[v.clone(), w]).unwrap(), 1);
    assert_eq!(rank_q_i(&[v, vec![g(1, 0), g(0, 0)]]).unwrap(), 2);
}

#[test]
fn pinching_changes_cross_parity_state() {
    let tm = cj::two_mode().unwrap();
    let half = gq(qr(1, 2));
    let rho = cj::cross_parity_rho();
    let pinched = cj::pinch(&rho, &[tm.p_even.clone(), tm.p_odd.clone()]);
    assert_ne!(pinched, rho);
    assert_eq!(pinched[0][1], G::zero());
    assert_eq!(pinched[0][0], half);
    // the odd generator gamma_3 = Z X does see the coherence; the even gamma_3 gamma_1 does not
    let gammas = &tm.gammas;
    assert_eq!(trace(&mmul(&gammas[2], &rho)), g(1, 0));
    assert_eq!(trace(&mmul(&gammas[2], &pinched)), G::zero());
    let even = mmul(&gammas[2], &gammas[0]);
    assert_eq!(trace(&mmul(&even, &rho)), trace(&mmul(&even, &pinched)));
}

#[test]
fn full_algebra_has_trivial_center() {
    let tm = cj::two_mode().unwrap();
    let basis = cj::generated_algebra(&tm.gammas).unwrap();
    assert_eq!(basis.len(), 16);
    assert_eq!(cj::center_dimension(&basis, &tm.gammas).unwrap(), 1);
}

#[test]
fn cli_json_and_text() {
    let bin = env!("CARGO_BIN_EXE_check_car_jordan_wigner");
    let out = Command::new(bin).arg("--json").output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    let data: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(data["ok"], true);
    assert_eq!(data["label"], "FINITE_COMPUTATION");
    assert_eq!(data["cases"][5]["detail"]["span_rank"], 64);
    assert_eq!(data["cases"][8]["detail"]["10"], -1);
    let text = String::from_utf8(Command::new(bin).output().unwrap().stdout).unwrap();
    assert!(text.contains("ok   clifford_minkowski_1_3: {'volume_square': -1, 'span_rank': 16}"), "{text}");
    assert!(
        text.contains("ok   refusal:span_without_one_generator: refused: products span rank 8, not the full algebra dimension 16"),
        "{text}"
    );
    assert!(text.contains("summary: 20/20 cases ok (11 valid accepted, 9 adversarial refused) FINITE_COMPUTATION: PASS"), "{text}");
}
