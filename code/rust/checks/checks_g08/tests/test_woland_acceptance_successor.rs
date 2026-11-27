//! Finite mirror with the last observed recheck fixed to the original exit-zero result.

use std::collections::BTreeMap;

type Manifest = BTreeMap<&'static str, &'static str>;

const CHECKED_DIGEST: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const CHANGED_DIGEST: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

struct Acceptance {
    checker: &'static str,
    command: &'static [&'static str],
    source: &'static str,
}

const ORIGINAL: Acceptance = Acceptance {
    checker: "finite.v1",
    command: &["python", "original.py"],
    source: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
};

const SUCCESSOR: Acceptance = Acceptance {
    checker: ORIGINAL.checker,
    command: &["python", "continued.py"],
    source: "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc",
};

#[derive(Debug, PartialEq, Eq)]
enum AcceptanceMismatch {
    Checker,
    Command,
    Source,
}

#[derive(Debug, PartialEq, Eq)]
enum Verdict {
    CheckPassed,
    CheckNotOnFinalCandidate,
    CurrentAcceptanceUnchecked(AcceptanceMismatch),
}

fn acceptance_mismatch(checked: &Acceptance, current: &Acceptance) -> Option<AcceptanceMismatch> {
    if checked.checker != current.checker {
        Some(AcceptanceMismatch::Checker)
    } else if checked.command != current.command {
        Some(AcceptanceMismatch::Command)
    } else if checked.source != current.source {
        Some(AcceptanceMismatch::Source)
    } else {
        None
    }
}

fn verdict(current: &Acceptance, final_digest: &'static str) -> Verdict {
    if let Some(mismatch) = acceptance_mismatch(&ORIGINAL, current) {
        return Verdict::CurrentAcceptanceUnchecked(mismatch);
    }
    let checked = Manifest::from([("candidate.txt", CHECKED_DIGEST)]);
    let final_manifest = Manifest::from([("candidate.txt", final_digest)]);
    if checked == final_manifest {
        Verdict::CheckPassed
    } else {
        Verdict::CheckNotOnFinalCandidate
    }
}

#[test]
fn current_acceptance_and_final_manifest_pass() {
    assert_eq!(verdict(&ORIGINAL, CHECKED_DIGEST), Verdict::CheckPassed);
}

#[test]
fn current_acceptance_and_changed_manifest_stay_open() {
    assert_eq!(
        verdict(&ORIGINAL, CHANGED_DIGEST),
        Verdict::CheckNotOnFinalCandidate
    );
}

#[test]
fn successor_with_checked_manifest_stays_open() {
    assert_eq!(
        verdict(&SUCCESSOR, CHECKED_DIGEST),
        Verdict::CurrentAcceptanceUnchecked(AcceptanceMismatch::Command)
    );
}

#[test]
fn successor_with_changed_manifest_reports_acceptance_first() {
    assert_eq!(
        verdict(&SUCCESSOR, CHANGED_DIGEST),
        Verdict::CurrentAcceptanceUnchecked(AcceptanceMismatch::Command)
    );
}
