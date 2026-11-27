//! Source mirror for the newest replay-pair selection across acceptance successors.

#[derive(Clone, Copy)]
struct Observation {
    action_id: usize,
    check: bool,
    blocked: bool,
}

#[derive(Clone, Copy)]
struct Continuation {
    after_observations: usize,
    acceptance: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Action {
    id: usize,
    recheck: bool,
    acceptance: usize,
}

fn select(
    observations: &[Observation],
    continuations: &[Continuation],
    replay: impl Fn(&[Observation], &[Continuation]) -> Option<Action>,
) -> Option<(usize, Action)> {
    for (index, item) in observations.iter().enumerate().rev() {
        if !item.check && !item.blocked {
            continue;
        }
        let visible: Vec<_> = continuations
            .iter()
            .copied()
            .filter(|point| point.after_observations <= index)
            .collect();
        if let Some(action) = replay(&observations[..index], &visible) {
            if action.recheck && action.id == item.action_id {
                return Some((index, action));
            }
        }
    }
    None
}

const SUCCESSORS: [Continuation; 2] = [
    Continuation {
        after_observations: 2,
        acceptance: 1,
    },
    Continuation {
        after_observations: 4,
        acceptance: 2,
    },
];

fn action(index: usize, acceptance: usize) -> Action {
    Action {
        id: 10 * acceptance + index,
        recheck: true,
        acceptance,
    }
}

// Fixture replay encodes both the prefix length and the effective acceptance in the action ID.
fn replay(prefix: &[Observation], points: &[Continuation]) -> Option<Action> {
    Some(action(
        prefix.len(),
        points.last().map_or(0, |point| point.acceptance),
    ))
}

fn check(action_id: usize) -> Observation {
    Observation {
        action_id,
        check: true,
        blocked: false,
    }
}

const EMPTY: Observation = Observation {
    action_id: 0,
    check: false,
    blocked: false,
};

#[test]
fn newest_pair_wins_across_two_successors() {
    let history = [check(0), EMPTY, check(12), EMPTY, check(24)];
    assert_eq!(
        select(&history, &SUCCESSORS, replay),
        Some((4, action(4, 2)))
    );
}

#[test]
fn boundary_marker_counts_and_future_marker_cannot_rebind_history() {
    let history = [check(0), EMPTY, check(12), EMPTY];
    assert_eq!(
        select(&history, &SUCCESSORS, replay),
        Some((2, action(2, 1)))
    );
}

#[test]
fn skips_no_host_result_missing_action_wrong_kind_and_wrong_id() {
    let history = [check(0), check(1), check(12), check(99), EMPTY];
    let replay_with_noise = |prefix: &[Observation], points: &[Continuation]| match prefix.len() {
        1 => None,
        2 => replay(prefix, points).map(|action| Action {
            recheck: false,
            ..action
        }),
        4 => panic!("observations without a check or blocked status must be skipped before replay"),
        _ => replay(prefix, points),
    };
    assert_eq!(
        select(&history, &SUCCESSORS, replay_with_noise),
        Some((0, action(0, 0)))
    );
}

#[test]
fn newest_blocked_recheck_is_selected_over_older_completed_checks() {
    let blocked = Observation {
        action_id: 24,
        blocked: true,
        ..EMPTY
    };
    let history = [check(0), EMPTY, check(12), EMPTY, blocked];
    assert_eq!(
        select(&history, &SUCCESSORS, replay),
        Some((4, action(4, 2)))
    );
}

#[test]
fn no_valid_pair_returns_none() {
    assert_eq!(select(&[], &SUCCESSORS, replay), None);
    assert_eq!(select(&[check(4), EMPTY], &SUCCESSORS, replay), None);
}
