use inquiry_boundary::guarded_updates::guarded_run;

#[test]
fn unsafe_overwrites_keep_the_last_admitted_pair() {
    let initial = (false, false);
    let blocked = (true, true);
    let admitted = (true, false);
    let safe = |pair: &(bool, bool)| *pair != blocked;
    let overwrite = |action: &(bool, bool), _: &(bool, bool)| *action;
    assert_eq!(
        guarded_run(initial, &[blocked], overwrite, safe),
        Some(initial)
    );
    assert_eq!(
        guarded_run(initial, &[blocked, admitted, blocked], overwrite, safe),
        Some(admitted)
    );
}

#[test]
fn an_invalid_initial_state_never_calls_the_step_function() {
    assert_eq!(
        guarded_run(
            1,
            &[()],
            |_, _| panic!("unexpected proposal"),
            |state| *state == 0
        ),
        None
    );
    assert_eq!(
        guarded_run(1, &[] as &[()], |_, _| 0, |state| *state == 0),
        None
    );
}

#[test]
fn all_three_state_two_action_models_match_the_reference_trace() {
    let maps: Vec<_> = (0..27).map(|n| [n % 3, n / 3 % 3, n / 9]).collect();
    let mut cases = 0;
    for left in &maps {
        for right in &maps {
            let steps = [left, right];
            for admitted in 0..8 {
                let safe = |state: &usize| admitted & (1 << state) != 0;
                for initial in 0..3 {
                    for length in 0..=3 {
                        for encoded in 0..1 << length {
                            let word: Vec<_> = (0..length).map(|i| (encoded >> i) & 1).collect();
                            let expected = if safe(&initial) {
                                let mut current = initial;
                                for &action in &word {
                                    let candidate = steps[action][current];
                                    if admitted & (1 << candidate) != 0 {
                                        current = candidate;
                                    }
                                }
                                assert!(safe(&current));
                                Some(current)
                            } else {
                                None
                            };
                            assert_eq!(
                                guarded_run(initial, &word, |&a, &s| steps[a][s], safe),
                                expected
                            );
                            cases += 1;
                        }
                    }
                }
            }
        }
    }
    assert_eq!(cases, 262_440);
}
