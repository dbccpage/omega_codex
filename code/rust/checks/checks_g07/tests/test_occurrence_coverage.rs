use checks_g07::check_admission_replay::licenses_indexed_occurrence;

/// The indexed checker sees two entries. Independently vary the intended
/// occupants, their reports and every possible interpretation of those entries.
#[test]
fn transferring_an_accepted_table_requires_coverage_and_binding() {
    let mut examined = 0;
    let mut transferred = 0;
    let mut uncovered_duplicate = false;
    let mut misbound_missing_fiber = false;

    for size in 1usize..=4 {
        for mask in 0..(1usize << size) {
            let report: Vec<bool> = (0..size).map(|x| mask & (1 << x) != 0).collect();
            let has_unique_fibers = [false, true]
                .iter()
                .all(|bit| report.iter().filter(|value| *value == bit).count() == 1);
            for bits in [[false, true], [true, false]] {
                assert!(licenses_indexed_occurrence(b"<>", 0, Some((0, &bits))));
                for first in 0..size {
                    for second in 0..size {
                        let index = [first, second];
                        let covers = (0..size).all(|x| index.contains(&x));
                        let binds = [report[first], report[second]] == bits;
                        examined += 1;
                        if covers && binds {
                            assert!(has_unique_fibers, "{report:?} {index:?} {bits:?}");
                            transferred += 1;
                        }
                        if bits == [false, true] && index == [0, 1] {
                            if report == [false, true, false] {
                                uncovered_duplicate = !covers && binds && !has_unique_fibers;
                            }
                            if report == [false, false] {
                                misbound_missing_fiber = covers && !binds && !has_unique_fibers;
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!((examined, transferred), (692, 4));
    assert!(uncovered_duplicate);
    assert!(misbound_missing_fiber);
}
