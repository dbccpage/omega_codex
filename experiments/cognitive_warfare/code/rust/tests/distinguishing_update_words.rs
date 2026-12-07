use inquiry_boundary::report_fibers::{
    future_partition, shortest_distinguishing_word, DistinguishingWordError,
};

#[test]
fn prefers_a_shorter_word_even_when_its_first_action_is_later() {
    let reports = [0, 0, 0, 1];
    let updates = [vec![2, 1, 3, 3], vec![3, 1, 2, 3]];
    assert_eq!(
        shortest_distinguishing_word(&reports, &updates, 0, 1),
        Ok(Some(vec![1]))
    );
}

#[test]
fn reconstructs_a_word_in_execution_order() {
    let reports = [0, 0, 0, 1];
    let updates = [vec![1, 1, 3, 3], vec![0, 2, 2, 3]];
    assert_eq!(
        shortest_distinguishing_word(&reports, &updates, 0, 1),
        Ok(Some(vec![1, 0]))
    );
}

#[test]
fn handles_empty_words_stable_cycles_and_invalid_inputs() {
    assert_eq!(
        shortest_distinguishing_word(&[0, 1], &[], 0, 1),
        Ok(Some(vec![]))
    );
    assert_eq!(
        shortest_distinguishing_word(&[0, 0], &[vec![1, 0]], 0, 1),
        Ok(None)
    );
    assert_eq!(
        shortest_distinguishing_word(&[0, 1], &[vec![2, 0]], 0, 1),
        Err(DistinguishingWordError::InvalidTransitionTable)
    );
    assert_eq!(
        shortest_distinguishing_word(&[0, 1], &[], 0, 2),
        Err(DistinguishingWordError::StateOutOfRange { state: 2 })
    );
}

#[test]
fn all_three_state_two_action_tables_match_partition_and_word_enumeration() {
    // There are 27 total maps on three states and eight binary reports.
    // A nontrivial initial partition has at least two classes, so after
    // one strict split it is discrete. Length 0 or 1 suffices on this carrier.
    let maps: Vec<Vec<_>> = (0..27).map(|n| vec![n % 3, n / 3 % 3, n / 9]).collect();
    for mask in 0..8 {
        let reports: Vec<_> = (0..3).map(|state| (mask >> state) & 1).collect();
        for first in &maps {
            for second in &maps {
                let updates = [first.clone(), second.clone()];
                let classes = future_partition(&reports, &updates).unwrap();
                for left in 0..3 {
                    for right in 0..3 {
                        let word =
                            shortest_distinguishing_word(&reports, &updates, left, right).unwrap();
                        let oracle = if reports[left] != reports[right] {
                            Some(vec![])
                        } else {
                            updates
                                .iter()
                                .position(|row| reports[row[left]] != reports[row[right]])
                                .map(|action| vec![action])
                        };
                        assert_eq!(word, oracle);
                        assert_eq!(word.is_none(), classes[left] == classes[right]);
                    }
                }
            }
        }
    }
}
