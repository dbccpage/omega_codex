use std::collections::{BTreeMap, BTreeSet, VecDeque};

const MAX_WRITES: usize = 6;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Run {
    occupied: u8,
    writes: usize,
    resets: usize,
}

fn reachable_runs(capacity: usize) -> BTreeSet<Run> {
    let start = Run {
        occupied: 0,
        writes: 0,
        resets: 0,
    };
    let mut seen = BTreeSet::from([start]);
    let mut queue = VecDeque::from([start]);
    while let Some(run) = queue.pop_front() {
        for cell in 0..capacity {
            let bit = 1 << cell;
            let next = if run.occupied & bit != 0 {
                Run {
                    occupied: run.occupied ^ bit,
                    resets: run.resets + 1,
                    ..run
                }
            } else if run.writes < MAX_WRITES {
                Run {
                    occupied: run.occupied | bit,
                    writes: run.writes + 1,
                    ..run
                }
            } else {
                continue;
            };
            if seen.insert(next) {
                queue.push_back(next);
            }
        }
    }
    seen
}

#[test]
fn reset_minima_for_fresh_writes_and_completed_cycles() {
    for capacity in 0..=4 {
        let states = reachable_runs(capacity);
        for run in &states {
            assert_eq!(run.resets + run.occupied.count_ones() as usize, run.writes);
        }
        for writes in 0..=MAX_WRITES {
            let outcomes = states.iter().filter(|s| s.writes == writes);
            let minimum = outcomes.clone().map(|s| s.resets).min();
            let cycle = outcomes.filter(|s| s.occupied == 0).map(|s| s.resets).min();
            if capacity == 0 && writes > 0 {
                assert_eq!((minimum, cycle), (None, None));
            } else {
                assert_eq!(minimum, Some(writes.saturating_sub(capacity)));
                assert_eq!(cycle, Some(writes));
            }
        }
    }
}

// Each row is an equally likely input trial. Keeping multiplicities distinguishes
// an equiprobable pair from two trials that both leave the same record.
fn multiplicities<T: Ord>(rows: impl IntoIterator<Item = T>) -> Vec<usize> {
    let mut counts = BTreeMap::new();
    for row in rows {
        *counts.entry(row).or_insert(0) += 1;
    }
    let mut sizes: Vec<_> = counts.into_values().collect();
    sizes.sort_unstable();
    sizes
}

#[test]
fn copying_to_blank_and_resetting_have_different_observations() {
    let copy = |(source, cell): (bool, bool)| (source, source ^ cell);
    for source in [false, true] {
        assert_eq!(copy((source, false)), (source, source));
        for cell in [false, true] {
            assert_eq!(copy(copy((source, cell))), (source, cell));
        }
    }

    let erase = |_: bool| false;
    let uniform = [false, true];
    let known = [false, false];
    assert_eq!(multiplicities(uniform), [1, 1]);
    assert_eq!(multiplicities(uniform.map(erase)), [2]);
    assert_eq!(multiplicities(known), multiplicities(known.map(erase)));

    let copies = uniform.map(|source| copy((source, false)));
    assert_eq!(multiplicities(copies), [1, 1]);
    let source_retained = copies.map(|(source, cell)| (source, erase(cell)));
    assert_eq!(multiplicities(source_retained), [1, 1]);
}
