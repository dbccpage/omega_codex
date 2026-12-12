//! Two-signal independence needs a location witness, not only distinct names.
//!
//! Review finding (2026-11-17, anomalon 412505bf): the activation receipt kept only
//! kind, observer, subject and evidence digest. A regex hit on `phi1` in
//! `{"phi1":"0"}` and a host protected-field observation of the same key passed as
//! two independent signals. The same vectors run against the Python law in
//! `omega_engine_epistemic_immune_system/tests/unit/test_activation_independence_witness.py`.
use omega_epistemic_immune_system::activation::{
    evaluate_activation, DangerSignalInput, DangerSignalReceiptV1, DetectorHitInput,
    DetectorHitRefV1,
};
use omega_epistemic_immune_system::Refusal;

const SUBJECT: &str = "sha256:5b1e4a3c6f0b2d8e9a7c1f3e5d7b9a0c2e4f6a8b0d1c3e5f7a9b1d3c5e7f9a1b";
const PROFILE: &str = "sha256:1111111111111111111111111111111111111111111111111111111111111111";
const HIT: &str = "sha256:2222222222222222222222222222222222222222222222222222222222222222";
const EVIDENCE: &str = "sha256:3333333333333333333333333333333333333333333333333333333333333333";

fn hit(
    match_spans: Vec<[u64; 2]>,
    evaluated_kinds: Vec<&str>,
) -> Result<DetectorHitRefV1, Refusal> {
    DetectorHitRefV1::new(DetectorHitInput {
        hit_id: HIT.into(),
        spec_id: "guard_phi1".into(),
        failure_code: "guard_match".into(),
        subject_id: SUBJECT.into(),
        match_spans,
        evaluated_kinds: evaluated_kinds.into_iter().map(String::from).collect(),
    })
}

fn danger(evidence_spans: Vec<[u64; 2]>) -> Result<DangerSignalReceiptV1, Refusal> {
    DangerSignalReceiptV1::new(DangerSignalInput {
        signal_kind: "PROTECTED_FIELD_VIOLATION".into(),
        observer_id: "host-payload-structure-and-protected-fields".into(),
        subject_id: SUBJECT.into(),
        evidence_digest: EVIDENCE.into(),
        evidence_spans,
        producer_kind: "HOST".into(),
        authority_effect: "None".into(),
        schema_version: "omega.antiskill.danger-signal-receipt.v1".into(),
        receipt_id: String::new(),
    })
}

fn code(hit: &DetectorHitRefV1, danger: &DangerSignalReceiptV1) -> String {
    match evaluate_activation(PROFILE, Some(hit), Some(danger), true, false, "REFUSE") {
        Ok(_) => "ACTIVATED".into(),
        Err(refusal) => refusal.code,
    }
}

#[test]
fn one_protected_key_is_not_two_signals() -> Result<(), Refusal> {
    // {"phi1":"0"}: the regex matches phi1 at [2, 6); the host sees the key at [1, 7).
    assert_eq!(
        code(&hit(vec![[2, 6]], vec![])?, &danger(vec![[1, 7]])?),
        "TWO_SIGNAL_COLLAPSE"
    );
    Ok(())
}

#[test]
fn disjoint_locations_activate() -> Result<(), Refusal> {
    assert_eq!(
        code(&hit(vec![[9, 10]], vec![])?, &danger(vec![[1, 7]])?),
        "ACTIVATED"
    );
    Ok(())
}

#[test]
fn located_match_without_located_danger_is_refused() -> Result<(), Refusal> {
    assert_eq!(
        code(&hit(vec![[2, 6]], vec![])?, &danger(vec![])?),
        "TWO_SIGNAL_COLLAPSE"
    );
    Ok(())
}

#[test]
fn detector_that_evaluates_the_danger_kind_is_refused() -> Result<(), Refusal> {
    let detector = hit(vec![], vec!["PROTECTED_FIELD_VIOLATION"])?;
    assert_eq!(
        code(&detector, &danger(vec![[1, 7]])?),
        "TWO_SIGNAL_COLLAPSE"
    );
    Ok(())
}

#[test]
fn spans_are_bound_into_the_receipt_id() -> Result<(), Refusal> {
    let located = danger(vec![[1, 7]])?;
    let moved = danger(vec![[8, 9]])?;
    let unlocated = danger(vec![])?;
    assert_ne!(located.receipt_id(), moved.receipt_id());
    assert_ne!(located.receipt_id(), unlocated.receipt_id());
    Ok(())
}

#[test]
fn malformed_witnesses_are_refused() {
    assert!(hit(vec![[3, 3]], vec![]).is_err());
    assert!(hit(vec![[5, 2]], vec![]).is_err());
    assert!(hit(vec![], vec!["NOT_A_KIND"]).is_err());
    assert!(danger(vec![[0, 0]]).is_err());
    assert!(danger(vec![[0, 1]; 257]).is_err());
}
