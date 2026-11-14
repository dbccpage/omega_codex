//! Finite mirror of `WitnessedDifference.WolandFinalCandidate`.
//! Every case uses the same completed recheck with matching bindings and exit status zero.

use std::collections::BTreeMap;

type Manifest = BTreeMap<&'static str, &'static str>;

const CHECKED_DIGEST: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const CHANGED_DIGEST: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

#[derive(Debug, PartialEq, Eq)]
enum OpenReason {
    FinalManifestUnobserved,
    CheckNotOnFinalCandidate,
}

#[derive(Debug, PartialEq, Eq)]
enum Verdict {
    CheckPassed,
    OpenResidual(OpenReason),
}

fn observe_match(checked: &Manifest, final_manifest: &Manifest, grant: bool) -> Option<bool> {
    grant.then(|| checked == final_manifest)
}

fn decode(observed_match: Option<bool>) -> Verdict {
    match observed_match {
        Some(true) => Verdict::CheckPassed,
        Some(false) => Verdict::OpenResidual(OpenReason::CheckNotOnFinalCandidate),
        None => Verdict::OpenResidual(OpenReason::FinalManifestUnobserved),
    }
}

fn verdict_for_final_digest(final_digest: &'static str, grant: bool) -> Verdict {
    let checked = Manifest::from([("candidate.txt", CHECKED_DIGEST)]);
    let final_manifest = Manifest::from([("candidate.txt", final_digest)]);
    decode(observe_match(&checked, &final_manifest, grant))
}

#[test]
fn grant_passes_the_checked_candidate() {
    assert_eq!(
        verdict_for_final_digest(CHECKED_DIGEST, true),
        Verdict::CheckPassed
    );
}

#[test]
fn grant_rejects_stale_success_after_a_change() {
    assert_eq!(
        verdict_for_final_digest(CHANGED_DIGEST, true),
        Verdict::OpenResidual(OpenReason::CheckNotOnFinalCandidate)
    );
}

#[test]
fn withheld_grant_leaves_the_checked_candidate_open() {
    assert_eq!(
        verdict_for_final_digest(CHECKED_DIGEST, false),
        Verdict::OpenResidual(OpenReason::FinalManifestUnobserved)
    );
}

#[test]
fn withheld_grant_leaves_the_changed_candidate_open() {
    assert_eq!(
        verdict_for_final_digest(CHANGED_DIGEST, false),
        Verdict::OpenResidual(OpenReason::FinalManifestUnobserved)
    );
}
