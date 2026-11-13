//! Ports of test_core_unit.py, test_witness_unit.py, test_adversarial_witness_mutations.py,
//! plus SHA-256 vectors and digest parity with the Python implementation.

use omega_codex_kernels::wdp::core_types::{rat, rint, GaussianRational, RefusalCode, Refused, Value};
use omega_codex_kernels::wdp::digest::{canonical_json, payload_digest, sha256_hex};
use omega_codex_kernels::wdp::witness::{
    make_witness, verify_witness, ReaccessReceipt, Registration, WitnessReceipt,
};

fn map(entries: &[(&str, Value)]) -> Value {
    Value::Map(entries.iter().map(|(k, v)| ((*k).to_owned(), v.clone())).collect())
}

#[test]
fn sha256_standard_vectors() {
    assert_eq!(
        sha256_hex(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
}

/// Expected digests were computed with code/python/src/wdp on 2026-11-12.
#[test]
fn payload_digest_matches_python() {
    let d1 = payload_digest(&map(&[
        ("a", 1i64.into()),
        ("b", Value::List(vec![2i64.into(), 3i64.into()])),
    ]))
    .unwrap();
    assert_eq!(d1, "efbd0040190fb0871831e606c581f8a66db79d8e2bb836745a70051306956070");
    assert_eq!(
        payload_digest(&"token_alpha".into()).unwrap(),
        "e29b0d18247285a93144183d67cd2bf52928425a465d25ccb2b376e221f9a271"
    );
    assert_eq!(
        payload_digest(&map(&[("key", "val_1".into())])).unwrap(),
        "e5db9cc9dbc1928b25ed0c481c684a7f7699af7f8b3f4286f368fd83ea1df752"
    );
    let tricky = map(&[
        ("s", "\u{e9}\"\n\u{7f}".into()),
        ("n", Value::Null),
        ("t", true.into()),
        ("neg", (-5i64).into()),
    ]);
    assert_eq!(
        payload_digest(&tricky).unwrap(),
        "1b726777d131df4b249fe4ed17a2348de684fa2f56cbfca4644f40da64e398d8"
    );
    let bs = '\\';
    let want = format!(
        "{{\"n\":null,\"neg\":-5,\"s\":\"{bs}u00e9{bs}\"{bs}n{bs}u007f\",\"t\":true}}"
    );
    assert_eq!(canonical_json(&tricky).unwrap(), want);
}

#[test]
fn payload_digest_refuses_rationals() {
    let r = payload_digest(&Value::Rat(rat(1, 2))).unwrap_err();
    assert_eq!(r.code, RefusalCode::InvalidInput);
}

#[test]
fn gaussian_rational_arithmetic() {
    let z1 = GaussianRational::from_ints(1, 2);
    let z2 = GaussianRational::from_ints(3, 4);
    assert_eq!(&z1 + &z2, GaussianRational::from_ints(4, 6));
    assert_eq!(&z1 + &GaussianRational::from_ints(5, 0), GaussianRational::from_ints(6, 2));
    assert_eq!(&z2 - &z1, GaussianRational::from_ints(2, 2));
    assert_eq!(&z1 * &z2, GaussianRational::from_ints(-5, 10));
    assert_eq!(z1.norm_sq(), rint(5));
    assert_eq!(z1.conj(), GaussianRational::from_ints(1, -2));
    let one_plus_i = GaussianRational::from_ints(1, 1);
    let inv = one_plus_i.inverse().unwrap();
    assert_eq!(inv, GaussianRational::new(rat(1, 2), rat(-1, 2)));
    assert_eq!(&one_plus_i * &inv, GaussianRational::one());
    assert_eq!(GaussianRational::zero().inverse().unwrap_err().code, RefusalCode::InvalidInput);
    let z = GaussianRational::from_ints(5, 0);
    assert!(z.eq_rat(&rint(5)));
    assert_ne!(z, GaussianRational::from_ints(5, 1));
}

#[test]
fn rop_types() {
    let r = Refused::new(RefusalCode::CertificateMismatch, "tampered");
    assert_eq!(r.code.as_str(), "CERTIFICATE_MISMATCH");
    assert!(r.message.contains("tampered"));
}

#[test]
fn registration_defaults_to_retained() {
    let reg = Registration::new("carrier_0", "token_alpha".into(), 1);
    assert!(reg.retained);
    assert_eq!(reg.occurrence, 1);
}

#[test]
fn make_and_verify_witness_and_python_receipt_digest() {
    let reg = Registration::new("carrier_1", map(&[("id", "mark_1".into())]), 0);
    let receipt = make_witness(&reg, &map(&[("id", "mark_1".into())]), "eval_0").unwrap();
    assert!(receipt.reaccess.matches);
    assert_eq!(
        receipt.receipt_digest,
        "b9ad727dd6b68df69c17c94ebd97e32144d2c52bfb9b2007c7817bf18fd6d430"
    );
    assert_eq!(verify_witness(&receipt).unwrap(), receipt);
}

#[test]
fn make_witness_not_retained_and_mismatch() {
    let mut reg = Registration::new("carrier_2", "m".into(), 0);
    reg.retained = false;
    assert_eq!(make_witness(&reg, &"m".into(), "e").unwrap_err().code, RefusalCode::NotRetained);
    let reg = Registration::new("carrier_3", "expected_mark".into(), 0);
    assert_eq!(
        make_witness(&reg, &"different_mark".into(), "e").unwrap_err().code,
        RefusalCode::CertificateMismatch
    );
}

fn valid_receipt() -> WitnessReceipt {
    let reg = Registration::new("carrier_alpha", map(&[("key", "val_1".into())]), 0);
    make_witness(&reg, &map(&[("key", "val_1".into())]), "eval_0").unwrap()
}

fn flip(s: &str) -> String {
    let first = if s.starts_with('0') { "1" } else { "0" };
    format!("{first}{}", &s[1..])
}

fn assert_mismatch(r: &WitnessReceipt) {
    assert_eq!(verify_witness(r).unwrap_err().code, RefusalCode::CertificateMismatch);
}

#[test]
fn tampered_receipts_are_refused() {
    let base = valid_receipt();
    let mut t = base.clone();
    t.receipt_digest = "0".repeat(64);
    assert_mismatch(&t);

    let mut t = base.clone();
    t.reaccess = ReaccessReceipt {
        expected_digest: flip(&base.reaccess.expected_digest),
        ..base.reaccess.clone()
    };
    assert_mismatch(&t);

    let mut t = base.clone();
    t.reaccess.observed_digest = flip(&base.reaccess.observed_digest);
    assert_mismatch(&t);

    let mut t = base.clone();
    t.registration.carrier_id = "carrier_mutated".into();
    assert_mismatch(&t);

    let mut t = base.clone();
    t.registration.occurrence += 1;
    assert_mismatch(&t);

    let mut t = base.clone();
    t.reaccess.matches = false;
    assert_mismatch(&t);

    let mut t = base;
    t.registration.retained = false;
    assert_eq!(verify_witness(&t).unwrap_err().code, RefusalCode::NotRetained);
}
