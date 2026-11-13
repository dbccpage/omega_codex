#![cfg(feature = "grp_a")]
//! Tests for `check_tsirelson_sos` (the Tsirelson operator sum-of-squares instances, the
//! norm-admission controls, the deficit polynomial and the conductor of sqrt 2).
//! FINITE_COMPUTATION.
//!
//! Ported from tests/test_tsirelson_sos.py. Dropped from `test_inexact_inputs_refused`: the
//! float, bool and string constructor arguments (the Rust scalars are exact by type); its
//! last assertion (CHSH 3 refused by the squared bound) is kept. The case counts are 7 + 9,
//! not 7 + 10, because the script's float control is dropped.

use checks_g05::cycle_balance_phi1 as cb;
use checks_g05::tsirelson_sos as ts;
use std::process::Command;
use ts::{Scalar, QI, Z8};

const BIN: &str = env!("CARGO_BIN_EXE_check_tsirelson_sos");

#[test]
fn every_case_passes() {
    let res = ts::run_cases();
    for r in &res {
        assert!(r.ok, "{}: {:?}", r.case, r.detail);
    }
    assert_eq!(res.iter().filter(|r| r.expect == "accept").count(), 7);
    assert_eq!(res.iter().filter(|r| r.expect == "refuse").count(), 9);
}

#[test]
fn rational_instance_values() {
    let r = ts::rational_instance(None).unwrap();
    assert_eq!(r.chsh, cb::qf(14, 5));
    assert_eq!(r.chsh_sq, cb::qf(196, 25));
    assert_eq!(&r.variance_slack + &r.operator_slack, cb::qf(4, 25));
    assert_eq!(r.variance_slack, cb::q(0));
    assert_eq!(r.operator_slack, cb::qf(4, 25));
    assert!(&r.chsh * &r.chsh < cb::q(8));
    assert!(r.chsh > cb::q(2));
}

#[test]
fn zeta8_value_is_two_sqrt_two() {
    let (a0, a1, b0, b1) = ts::zeta8_instance();
    let (b, _) = ts::certify_operator_model([&a0, &a1], [&b0, &b1]).unwrap();
    let phi = vec![Z8::of(1), Z8::of(0), Z8::of(0), Z8::of(1)];
    let value = phi
        .iter()
        .zip(cb::mat_vec(&b, &phi))
        .fold(<Z8 as num_traits::Zero>::zero(), |s, (u, v)| s + u.conj() * v);
    // <phi|B|phi> / <phi|phi> = 2 s2, with <phi|phi> = 2
    assert_eq!(value, Z8::of(4) * ts::s2());
    assert_eq!(ts::s2() * ts::s2(), Z8::of(2));
}

#[test]
fn sos_certificate_on_pauli_settings() {
    // the integer Pauli settings reach S^2 eigenvalue 8, and the certificate still holds
    let (z, x, i2) = (ts::lift::<QI>(&ts::Z2), ts::lift::<QI>(&ts::X2), ts::lift::<QI>(&ts::I2));
    let (_s, s2m) =
        ts::certify_operator_model([&ts::kron(&z, &i2), &ts::kron(&x, &i2)], [&ts::kron(&i2, &z), &ts::kron(&i2, &x)])
            .unwrap();
    let v = vec![QI::of(1), QI::of(0), QI::of(0), QI::of(-1)];
    let want: Vec<QI> = v.iter().map(|c| QI::of(8) * c.clone()).collect();
    assert_eq!(cb::mat_vec(&s2m, &v), want);
}

#[test]
fn conductor_certificates() {
    for n in 1..=ts::N_MAX {
        let cert = ts::sqrt2_certificate(n).unwrap();
        ts::verify_sqrt2_certificate(n, &cert).unwrap();
        assert_eq!(cert.is_member(), n % 8 == 0, "{n}");
    }
    assert!(ts::verify_sqrt2_certificate(4, &ts::Sqrt2Certificate::Member(cb::ivec(&[0, 1, 0, -1]))).is_err());
    // 2 is not a square mod 11, but 11 != 1 mod 3
    assert!(ts::verify_sqrt2_certificate(3, &ts::Sqrt2Certificate::NonMember(11)).is_err());
    assert!(ts::sqrt2_certificate(0).is_err());
}

#[test]
fn cyclotomic_polynomials() {
    assert_eq!(ts::cyclotomic(8).unwrap(), cb::ivec(&[1, 0, 0, 0, 1]));
    assert_eq!(ts::cyclotomic(12).unwrap(), cb::ivec(&[1, 0, -1, 0, 1]));
    assert_eq!(ts::cyclotomic(1).unwrap(), cb::ivec(&[-1, 1]));
}

#[test]
fn squared_bound_refuses_three() {
    assert!(ts::require_squared_chsh_bound(&cb::q(3)).is_err());
    assert!(ts::require_squared_chsh_bound(&cb::qf(14, 5)).is_ok());
}

#[test]
fn sqrt2_field_order() {
    // 2 sqrt 2 - 14/5 > 0 > 14/5 - 2 sqrt 2, and 3 - 2 sqrt 2 > 0
    let x = ts::QS2::new(cb::qf(-14, 5), cb::q(2));
    assert_eq!(x.sign(), 1);
    assert_eq!((-x).sign(), -1);
    assert_eq!(ts::QS2::new(cb::q(3), cb::q(-2)).sign(), 1);
    assert_eq!(ts::QS2::new(cb::q(0), cb::q(0)).sign(), 0);
}

#[test]
fn cli_json() {
    let out = Command::new(BIN).arg("--json").output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let data: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(data["ok"], serde_json::Value::Bool(true));
    assert_eq!(data["label"], "FINITE_COMPUTATION");
    assert_eq!(data["cases"].as_array().unwrap().len(), 16);
    assert_eq!(data["cases"][0]["detail"]["chsh"], "14/5");
    let text = Command::new(BIN).output().unwrap();
    let text = String::from_utf8(text.stdout).unwrap();
    assert!(text.contains("16/16 cases ok (7 valid accepted, 9 adversarial refused)"), "{text}");
}
