//! Finite mirror of the verdict after one admitted acceptance successor.

use std::collections::BTreeMap;

type Manifest = BTreeMap<&'static str, &'static str>;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Binding {
    checker: &'static str,
    command: &'static [&'static str],
    task: &'static str,
    source: &'static str,
}

const ORIGINAL: Binding = Binding {
    checker: "finite.v1",
    command: &["python", "original.py"],
    task: "task",
    source: "original-source",
};

const SUCCESSOR: Binding = Binding {
    command: &["python", "continued.py"],
    source: "successor-source",
    ..ORIGINAL
};

#[derive(Clone)]
enum HostResult {
    Blocked,
    Completed {
        binding: Binding,
        checked: Manifest,
        exit: i32,
    },
}

struct ReplayedRecheck {
    action: Binding,
    result: HostResult,
}

#[derive(Debug, PartialEq, Eq)]
enum Verdict {
    CurrentAcceptanceUnchecked,
    LastRecheckBlocked,
    CheckBindingMismatch,
    CheckNotOnFinalCandidate,
    CheckPassed,
    CheckFailed,
}

fn verdict(rechecks: &[ReplayedRecheck], final_manifest: &Manifest) -> Verdict {
    let latest = rechecks.last().expect("fixture always has a prior recheck");
    if latest.action != SUCCESSOR {
        return Verdict::CurrentAcceptanceUnchecked;
    }
    match &latest.result {
        HostResult::Blocked => Verdict::LastRecheckBlocked,
        HostResult::Completed { binding, .. } if *binding != latest.action => {
            Verdict::CheckBindingMismatch
        }
        HostResult::Completed { checked, .. } if checked != final_manifest => {
            Verdict::CheckNotOnFinalCandidate
        }
        HostResult::Completed { exit: 0, .. } => Verdict::CheckPassed,
        HostResult::Completed { .. } => Verdict::CheckFailed,
    }
}

fn manifest(digest: &'static str) -> Manifest {
    Manifest::from([("candidate.txt", digest)])
}

fn prior(exit: i32) -> ReplayedRecheck {
    ReplayedRecheck {
        action: ORIGINAL,
        result: HostResult::Completed {
            binding: ORIGINAL,
            checked: manifest("original-digest"),
            exit,
        },
    }
}

fn after_successor(result: HostResult, final_manifest: &Manifest, expected: Verdict) {
    for exit in [0, 1] {
        let rechecks = [
            prior(exit),
            ReplayedRecheck {
                action: SUCCESSOR,
                result: result.clone(),
            },
        ];
        assert_eq!(verdict(&rechecks, final_manifest), expected);
    }
}

fn completed(exit: i32) -> HostResult {
    HostResult::Completed {
        binding: SUCCESSOR,
        checked: manifest("final-digest"),
        exit,
    }
}

#[test]
fn old_recheck_stays_open_for_either_exit() {
    for exit in [0, 1] {
        assert_eq!(
            verdict(&[prior(exit)], &manifest("original-digest")),
            Verdict::CurrentAcceptanceUnchecked
        );
    }
}

#[test]
fn blocked_successor_does_not_fall_back() {
    after_successor(
        HostResult::Blocked,
        &manifest("final-digest"),
        Verdict::LastRecheckBlocked,
    );
}

#[test]
fn binding_mismatch_precedes_changed_manifest() {
    after_successor(
        HostResult::Completed {
            binding: Binding {
                source: ORIGINAL.source,
                ..SUCCESSOR
            },
            checked: manifest("older-digest"),
            exit: 0,
        },
        &manifest("final-digest"),
        Verdict::CheckBindingMismatch,
    );
}

#[test]
fn successful_successor_on_final_manifest_passes() {
    after_successor(
        completed(0),
        &manifest("final-digest"),
        Verdict::CheckPassed,
    );
}

#[test]
fn failed_successor_on_final_manifest_fails() {
    after_successor(
        completed(1),
        &manifest("final-digest"),
        Verdict::CheckFailed,
    );
}

#[test]
fn successful_successor_on_changed_manifest_stays_open() {
    after_successor(
        completed(0),
        &manifest("changed-digest"),
        Verdict::CheckNotOnFinalCandidate,
    );
}

#[test]
fn failed_successor_on_changed_manifest_stays_open() {
    after_successor(
        completed(1),
        &manifest("changed-digest"),
        Verdict::CheckNotOnFinalCandidate,
    );
}
