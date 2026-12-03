include!("pair_marginals.rs");

fn total_value(table: Table, values: [i64; 4]) -> i64 {
    table.0.into_iter().flatten().zip(values).map(|(count, value)| i64::from(count) * value).sum()
}

#[test]
fn reports_determine_exactly_affine_bundle_values() {
    use std::collections::BTreeMap;

    for empty in -1..=1 {
        for second in -1..=1 {
            for first in -1..=1 {
                for both in -1..=1 {
                    let values = [empty, second, first, both];
                    let mut answers = BTreeMap::new();
                    let mut determined = true;
                    for word in 0..81u32 {
                        let t = Table([[word % 3, (word / 3) % 3], [(word / 9) % 3, word / 27]]);
                        let report = t.marginals();
                        let actual = total_value(t, values);
                        let mass = i64::from(report.0[0] + report.0[1]);
                        let by_report = empty * mass + (first - empty) * i64::from(report.0[1])
                            + (second - empty) * i64::from(report.1[1]);
                        assert_eq!(actual - by_report, (empty + both - first - second) * i64::from(t.0[1][1]));
                        if let Some(prior) = answers.insert(report, actual) {
                            determined &= prior == actual;
                        }
                    }
                    assert_eq!(determined, empty + both == first + second);
                }
            }
        }
    }
}

#[test]
fn unit_demand_separates_lotteries_at_the_same_marginals() {
    let together = Table([[1, 0], [0, 1]]);
    let apart = Table([[0, 1], [1, 0]]);
    assert_eq!(together.marginals(), apart.marginals());
    assert_eq!(total_value(together, [0, 1, 1, 1]), 1);
    assert_eq!(total_value(apart, [0, 1, 1, 1]), 2);
}
