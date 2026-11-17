use inquiry_boundary::report_fibers::{first_fiber_collision, InvalidTransitionTable};
use std::collections::HashSet;

#[test]
fn finite_checker_matches_reachability_on_all_three_state_tables() {
    let maps: Vec<Vec<usize>> = (0..27)
        .map(|index| vec![index % 3, index / 3 % 3, index / 9])
        .collect();

    for mask in 0..8 {
        let reports: Vec<_> = (0..3).map(|state| mask & (1 << state) != 0).collect();
        for first in &maps {
            for second in &maps {
                let updates = [first.clone(), second.clone()];
                let mut todo = Vec::new();
                for left in 0..3 {
                    for right in 0..3 {
                        if reports[left] == reports[right] {
                            todo.push((left, right));
                        }
                    }
                }
                let mut visited = HashSet::new();
                let mut distinguishes = false;
                while let Some((left, right)) = todo.pop() {
                    if !visited.insert((left, right)) {
                        continue;
                    }
                    distinguishes |= reports[left] != reports[right];
                    for row in &updates {
                        todo.push((row[left], row[right]));
                    }
                }

                let witness = first_fiber_collision(&reports, &updates).unwrap();
                assert_eq!(witness.is_some(), distinguishes);
                if let Some(witness) = witness {
                    let row = &updates[witness.update];
                    assert_eq!(reports[witness.left], reports[witness.right]);
                    assert_ne!(reports[row[witness.left]], reports[row[witness.right]]);
                }
            }
        }
    }
}

#[test]
fn empty_domains_are_vacuous_and_malformed_tables_are_refused() {
    assert_eq!(first_fiber_collision::<bool>(&[], &[vec![]]), Ok(None));
    assert_eq!(first_fiber_collision(&[true, true], &[]), Ok(None));
    assert_eq!(
        first_fiber_collision(&[false, false, true], &[vec![0, 2, 0], vec![]]),
        Err(InvalidTransitionTable)
    );
    assert_eq!(
        first_fiber_collision(&[true], &[vec![1]]),
        Err(InvalidTransitionTable)
    );
}
