#![cfg(feature = "x_g06")]
//! Tests for `check_shadow_descent` (`checks_g06::shadow_descent`): population shadows of
//! finite channels, the measure-and-prepare lift, phase averaging, the decoherence
//! functional and Gaussian preimages of simplex points. FINITE_COMPUTATION.
//!
//! Ported from tests/test_shadow_descent.py. The fixture channels are private to the
//! ported module, so they are rebuilt here from the same literals. Dropped: the assertion
//! that `gnorm` returns a `Fraction` object (a Python type identity). The command-line
//! test reads the rendered `--json` text from the library instead of spawning the binary
//! of another crate.

use checks_g06::shadow_descent as sd;
use checks_g06::shadow_descent::{e, ef, ep, ints, qf, Fam, Kernel, E, G, Q, X};

const VALID: [&str; 10] = [
    "amplitude_damping_shadow",
    "composition_defect",
    "decoherence_functional",
    "measure_prepare_lift",
    "phase_average_dephasing",
    "shadow_depends_on_basis",
    "shadow_does_not_fix_channel",
    "shadow_is_choi_diagonal",
    "simplex_preimages",
    "stochastic_l1_contraction_box",
];
const REFUSALS: [&str; 8] = [
    "refusal:float_entry",
    "refusal:forged_shadow",
    "refusal:leaky",
    "refusal:non_unit_phase",
    "refusal:not_probability",
    "refusal:signed_choi_lift",
    "refusal:signed_lift",
    "refusal:trivial_group_dephasing",
];

fn xf(n: i64, d: i64) -> X {
    X::Frac(qf(n, d))
}

fn xi(n: i64) -> X {
    X::Int(n)
}

fn hadamard() -> Fam {
    sd::channel(&[(xf(1, 2), ints(&[&[1, 1], &[1, -1]]))]).unwrap()
}

fn h_then_dephase() -> Fam {
    sd::channel(&[(xf(1, 2), ints(&[&[1, 1], &[0, 0]])), (xf(1, 2), ints(&[&[0, 0], &[1, -1]]))]).unwrap()
}

fn depolarising() -> Fam {
    let y: Vec<Vec<E>> = vec![vec![e(0), ep(0, -1)], vec![ep(0, 1), e(0)]];
    sd::channel(&[
        (xf(1, 4), ints(&[&[1, 0], &[0, 1]])),
        (xf(1, 4), ints(&[&[0, 1], &[1, 0]])),
        (xf(1, 4), y),
        (xf(1, 4), ints(&[&[1, 0], &[0, -1]])),
    ])
    .unwrap()
}

fn half() -> Kernel {
    vec![vec![qf(1, 2), qf(1, 2)], vec![qf(1, 2), qf(1, 2)]]
}

fn g(re: (i64, i64), im: (i64, i64)) -> G {
    G(qf(re.0, re.1), qf(im.0, im.1))
}

#[test]
fn every_case_present_and_ok() {
    let rows = sd::run_cases();
    let mut names: Vec<&str> = rows.iter().map(|r| r.case.as_str()).collect();
    names.sort();
    let mut want: Vec<&str> = VALID.iter().chain(REFUSALS.iter()).copied().collect();
    want.sort();
    assert_eq!(names, want);
    for r in &rows {
        assert!(r.ok, "{}: {}", r.case, r.detail);
        if REFUSALS.contains(&r.case.as_str()) {
            assert_eq!(r.expect, "refuse");
            assert!(r.detail.starts_with("refused:"), "{}: {}", r.case, r.detail);
        }
    }
}

#[test]
fn shared_shadow_values() {
    assert_eq!(sd::shadow(&hadamard()), half());
    assert_eq!(sd::shadow(&depolarising()), half());
    assert_eq!(sd::shadow(&h_then_dephase()), half());
    let ket0 = sd::gmi(&[&[1, 0], &[0, 0]]);
    assert_ne!(sd::apply(&hadamard(), &ket0), sd::apply(&depolarising(), &ket0));
}

#[test]
fn composition_defect_value() {
    let rot: Vec<Vec<E>> = vec![vec![ef(3, 5), ef(-4, 5)], vec![ef(4, 5), ef(3, 5)]];
    let r = sd::channel(&[(xi(1), rot)]).unwrap();
    let k = sd::shadow(&r);
    let kt: Kernel = (0..2).map(|i| (0..2).map(|j| k[j][i].clone()).collect()).collect();
    assert_eq!(
        sd::rmul(&kt, &k),
        vec![vec![qf(337, 625), qf(288, 625)], vec![qf(288, 625), qf(337, 625)]]
    );
}

#[test]
fn lift_values() {
    let k = vec![vec![xf(9, 25), xi(0)], vec![xf(16, 25), xi(1)]];
    let want: Kernel = vec![vec![qf(9, 25), qf(0, 1)], vec![qf(16, 25), qf(1, 1)]];
    assert_eq!(sd::shadow(&sd::lift(&k).unwrap()), want);
    // 1/2 is not a rational square
    assert!(sd::lift(&[vec![xf(1, 2), xi(0)], vec![xf(1, 2), xi(1)]]).is_err());
    // column sum 1/2
    assert!(sd::lift(&[vec![xf(1, 4), xi(0)], vec![xf(1, 4), xi(1)]]).is_err());
}

#[test]
fn amplitude_damping_decay_probability() {
    let damp = sd::channel(&[
        (xi(1), vec![vec![e(1), e(0)], vec![e(0), ef(3, 5)]]),
        (xi(1), vec![vec![e(0), ef(4, 5)], vec![e(0), e(0)]]),
    ])
    .unwrap();
    assert_eq!(sd::shadow(&damp)[0][1], qf(16, 25));
}

#[test]
fn dephasing_refusals() {
    sd::claim_dephases(&sd::phase_group(&[(xi(1), xi(0)), (xi(-1), xi(0))]).unwrap(), 3).unwrap();
    assert!(sd::claim_dephases(&sd::phase_group(&[(xi(1), xi(0))]).unwrap(), 2).is_err());
    // unit entries whose sum is 2, not 0: the cross term survives
    assert!(sd::claim_dephases(&sd::phase_group(&[(xi(1), xi(0)), (xi(1), xi(0))]).unwrap(), 2).is_err());
}

#[test]
fn preimages() {
    let gauss = |p: &[X]| sd::gaussian_preimage_exists(p).unwrap();
    let rat = |p: &[X]| sd::rational_preimage_exists(p).unwrap();
    assert!(!gauss(&[xf(1, 4), xf(3, 4)]));
    assert!(gauss(&[xf(1, 3), xf(2, 3)]));
    assert!(!rat(&[xf(1, 3), xf(2, 3)]));
    assert!(!rat(&[xf(1, 4), xf(1, 4), xf(1, 2)]));
    assert!(rat(&[xf(1, 9), xf(4, 9), xf(4, 9)]));
    assert!(rat(&[xf(1, 2), xf(1, 2)]));
}

#[test]
fn gaussian_helpers_pinned() {
    assert_eq!(sd::gmul(&g((1, 2), (0, 1)), &g((0, 1), (1, 3))), g((0, 1), (1, 6)));
    assert_eq!(sd::gmul(&g((1, 1), (2, 1)), &g((3, 1), (-1, 2))), g((4, 1), (11, 2)));
    assert_eq!(sd::gadd(&g((1, 2), (1, 1)), &g((1, 3), (-1, 1))), g((5, 6), (0, 1)));
    assert_eq!(sd::gconj(&g((2, 3), (5, 7))), g((2, 3), (-5, 7)));
    assert_eq!(sd::gnorm(&g((3, 5), (4, 5))), Q::from_integer(1.into()));
}

#[test]
fn psd_and_claims() {
    let gm = |rows: Vec<Vec<E>>| sd::gm(&rows).unwrap();
    assert!(sd::is_psd(&gm(ints(&[&[1, 1], &[1, 1]]))));
    assert!(!sd::is_psd(&gm(ints(&[&[1, 2], &[2, 1]]))));
    assert!(!sd::is_psd(&gm(ints(&[&[0, 1], &[1, 0]]))));
    assert!(!sd::is_psd(&gm(vec![vec![e(1), ep(0, 1)], vec![ep(0, 1), e(1)]]))); // not Hermitian
    assert!(sd::is_psd(&gm(vec![vec![e(2), ep(0, 1)], vec![ep(0, -1), e(1)]])));
    let half_x = vec![vec![xf(1, 2), xf(1, 2)], vec![xf(1, 2), xf(1, 2)]];
    assert!(sd::claim_shadow(&hadamard(), &half_x).unwrap());
    assert!(sd::claim_shadow(&hadamard(), &[vec![xi(1), xi(0)], vec![xi(0), xi(1)]]).is_err());
}

#[test]
fn float_refused() {
    assert!(sd::exact(&X::Float(0.5)).is_err());
    assert!(sd::gm(&[vec![E::S(X::Float(0.5))]]).is_err());
}

#[test]
fn rendered_json_report() {
    let (text, code) = sd::render(&sd::run_cases(), true);
    assert_eq!(code, 0);
    let data: serde_json::Value = serde_json::from_str(&text).unwrap();
    assert_eq!(data["label"], "FINITE_COMPUTATION");
    assert_eq!(data["ok"], true);
    assert_eq!(data["cases"].as_array().unwrap().len(), VALID.len() + REFUSALS.len());
}
