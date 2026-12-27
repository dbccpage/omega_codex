use std::collections::{HashSet, VecDeque};

use inquiry_boundary::report_fibers::{future_partition, InvalidTransitionTable};

fn equal_by_pair_search(
    reports: &[usize],
    updates: &[Vec<usize>],
    left: usize,
    right: usize,
) -> bool {
    let mut queue = VecDeque::from([(left, right)]);
    let mut visited = HashSet::from([(left, right)]);
    while let Some((left, right)) = queue.pop_front() {
        if reports[left] != reports[right] {
            return false;
        }
        for row in updates {
            let pair = (row[left], row[right]);
            if visited.insert(pair) {
                queue.push_back(pair);
            }
        }
    }
    true
}

#[test]
fn four_state_refinement_matches_pair_search() {
    let mut cases = 0;
    for bits in 0..16 {
        let reports: Vec<_> = (0..4).map(|i| (bits >> i) & 1).collect();
        for transformation in 0..256 {
            let row: Vec<_> = (0..4).map(|i| (transformation >> (2 * i)) & 3).collect();
            let updates = [row];
            let classes = future_partition(&reports, &updates).unwrap();
            for left in 0..4 {
                for right in 0..4 {
                    assert_eq!(
                        classes[left] == classes[right],
                        equal_by_pair_search(&reports, &updates, left, right)
                    );
                    cases += 1;
                }
            }
        }
    }
    assert_eq!(cases, 65_536);
}

#[test]
fn several_rounds_and_multiple_actions_can_split_a_fiber() {
    let reports = [0, 0, 0, 1];
    let updates = [vec![1, 1, 3, 3], vec![0, 2, 2, 3]];
    // States 0 and 1 agree after either action alone. Taking action 1 and
    // then action 0 reaches state 1 from state 0 and state 3 from state 1.
    assert_eq!(future_partition(&reports, &updates), Ok(vec![0, 1, 2, 3]));
}

#[test]
fn identity_and_swap_match_the_archived_fixture() {
    let reports = [0, 0, 1, 1];
    let identity = vec![0, 1, 2, 3];
    let swap = vec![0, 2, 1, 3];
    assert_eq!(
        future_partition(&reports, std::slice::from_ref(&identity)),
        Ok(vec![0, 0, 1, 1])
    );
    assert_eq!(
        future_partition(&reports, &[identity, swap]),
        Ok(vec![0, 1, 2, 3])
    );
}

#[test]
fn empty_carriers_and_invalid_transition_tables() {
    assert_eq!(future_partition::<usize>(&[], &[vec![]]), Ok(vec![]));
    assert_eq!(future_partition(&[3, 4, 3], &[]), Ok(vec![0, 1, 0]));
    assert_eq!(
        future_partition(&[0], &[vec![]]),
        Err(InvalidTransitionTable)
    );
    assert_eq!(
        future_partition(&[0], &[vec![1]]),
        Err(InvalidTransitionTable)
    );
}
