//! Compose prefix replay with verdict evaluation for one original and two successors.

#[derive(Clone, Copy)]
struct Receipt {
    binding_matches: bool,
    manifest: u8,
    exit: i32,
}

#[derive(Clone, Copy)]
struct Observation {
    action_id: usize,
    blocked: bool,
    receipt: Option<Receipt>,
}

const GOOD: Receipt = Receipt {
    binding_matches: true,
    manifest: 7,
    exit: 0,
};
const EMPTY: Observation = Observation {
    action_id: 0,
    blocked: false,
    receipt: None,
};
// An admitted successor is effective at its activation index.
const STARTS: [usize; 3] = [0, 2, 4];

fn acceptance_at(index: usize, starts: &[usize]) -> usize {
    starts.partition_point(|&start| start <= index) - 1
}

fn replay_id(index: usize, acceptance: usize) -> usize {
    10 * acceptance + index
}

fn completed(index: usize, acceptance: usize, receipt: Receipt) -> Observation {
    Observation {
        action_id: replay_id(index, acceptance),
        receipt: Some(receipt),
        ..EMPTY
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Outcome {
    NoHostCheck,
    StaleAcceptance,
    Blocked,
    BindingMismatch,
    WrongManifest,
    Passed,
    Failed,
}

fn verdict(history: &[Observation], starts: &[usize], final_manifest: u8) -> Outcome {
    let current = acceptance_at(history.len(), starts);
    let selected = history.iter().enumerate().rev().find_map(|(index, item)| {
        if !item.blocked && item.receipt.is_none() {
            return None;
        }
        let historical = acceptance_at(index, starts);
        (item.action_id == replay_id(index, historical)).then_some((historical, item))
    });
    let Some((historical, item)) = selected else {
        return Outcome::NoHostCheck;
    };
    if historical != current {
        return Outcome::StaleAcceptance;
    }
    if item.blocked {
        return Outcome::Blocked;
    }
    match item.receipt {
        None => Outcome::NoHostCheck,
        Some(receipt) if !receipt.binding_matches => Outcome::BindingMismatch,
        Some(receipt) if receipt.manifest != final_manifest => Outcome::WrongManifest,
        Some(Receipt { exit: 0, .. }) => Outcome::Passed,
        Some(_) => Outcome::Failed,
    }
}

fn history(latest: Observation) -> [Observation; 5] {
    [
        completed(0, 0, GOOD),
        EMPTY,
        completed(2, 1, GOOD),
        EMPTY,
        latest,
    ]
}

#[test]
fn no_eligible_recheck_has_no_host_check() {
    assert_eq!(verdict(&[EMPTY; 5], &STARTS, 7), Outcome::NoHostCheck);
}

#[test]
fn activation_at_end_makes_last_recheck_stale() {
    assert_eq!(
        verdict(&history(EMPTY)[..4], &STARTS, 7),
        Outcome::StaleAcceptance
    );
}

#[test]
fn stale_blocked_pair_reports_stale_before_blocked() {
    let old_blocked = Observation {
        action_id: 12,
        blocked: true,
        ..EMPTY
    };
    let run = [completed(0, 0, GOOD), EMPTY, old_blocked, EMPTY];
    assert_eq!(verdict(&run, &STARTS, 7), Outcome::StaleAcceptance);
}

#[test]
fn current_blocked_pair_overrides_earlier_passes_and_its_payload() {
    let blocked = Observation {
        blocked: true,
        ..completed(4, 2, GOOD)
    };
    assert_eq!(verdict(&history(blocked), &STARTS, 7), Outcome::Blocked);
}

#[test]
fn current_pair_binding_and_manifest_precede_exit() {
    let bad_binding = Receipt {
        binding_matches: false,
        manifest: 3,
        ..GOOD
    };
    assert_eq!(
        verdict(&history(completed(4, 2, bad_binding)), &STARTS, 7),
        Outcome::BindingMismatch
    );
    for exit in [0, 1] {
        let wrong_manifest = Receipt {
            manifest: 3,
            exit,
            ..GOOD
        };
        assert_eq!(
            verdict(&history(completed(4, 2, wrong_manifest)), &STARTS, 7),
            Outcome::WrongManifest
        );
    }
}

#[test]
fn current_final_receipt_decides_both_exits_independent_of_earlier_receipts() {
    for (exit, expected) in [(0, Outcome::Passed), (1, Outcome::Failed)] {
        let mut run = history(completed(4, 2, Receipt { exit, ..GOOD }));
        assert_eq!(verdict(&run, &STARTS, 7), expected);
        run[0].receipt = None;
        run[2].receipt = Some(Receipt {
            binding_matches: false,
            exit: 99,
            ..GOOD
        });
        assert_eq!(verdict(&run, &STARTS, 7), expected);
    }
}

#[test]
fn invalid_newest_action_id_cannot_borrow_an_older_pass() {
    let wrong_id = completed(4, 1, GOOD);
    assert_eq!(
        verdict(&history(wrong_id), &STARTS, 7),
        Outcome::StaleAcceptance
    );
}
