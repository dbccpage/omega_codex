fn outcome_support(total: usize, accepted: usize) -> [bool; 2] {
    assert!(accepted <= total);
    [accepted < total, accepted > 0]
}

#[test]
fn minimax_over_all_interior_tickets() {
    for total in 2_usize..=80 {
        let worst_error = |estimate: usize| {
            (1..total)
                .map(|accepted| estimate.abs_diff(2 * accepted))
                .max()
                .unwrap()
        };
        let minimum = (0..=2 * total).map(worst_error).min().unwrap();
        assert_eq!(minimum, total - 2);
        assert_eq!(worst_error(total), minimum);
        assert!((1..total).all(|k| outcome_support(total, k) == [true, true]));
    }
}

#[test]
fn thresholds_separate_equal_support() {
    let total = 4;
    let tickets = [[true, false, false, false], [true, true, true, false]];
    let counts = tickets.map(|row| row.into_iter().filter(|&x| x).count());
    assert_eq!(outcome_support(total, counts[0]), outcome_support(total, counts[1]));
    assert!(3 * counts[0] <= total);
    assert!(3 * counts[1] >= 2 * total);
    assert_eq!(outcome_support(total, 0), [true, false]);
    assert_eq!(outcome_support(total, total), [false, true]);
}
