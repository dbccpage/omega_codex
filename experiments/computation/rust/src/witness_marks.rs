// Row order gives the order of witness bits. The readout is a bit mask over named ports.
type Row = [usize; 3];

fn value(readout: usize, port: usize) -> usize {
    (readout >> port) & 1
}

fn accepts_mark(row: Row, readout: usize, right: bool) -> bool {
    let end = if right { row[2] } else { row[1] };
    value(readout, row[0]) != value(readout, end)
}

fn count_mark_strings(rows: &[Row], readout: usize) -> usize {
    (0..1usize << rows.len())
        .filter(|marks| {
            rows.iter()
                .enumerate()
                .all(|(i, &row)| accepts_mark(row, readout, marks & (1 << i) != 0))
        })
        .count()
}

fn predicted_count(rows: &[Row], readout: usize) -> usize {
    let mut double_choices = 0;
    for &[a, l, r] in rows {
        let left = value(readout, a) != value(readout, l);
        let right = value(readout, a) != value(readout, r);
        match (left, right) {
            (false, false) => return 0,
            (true, true) => double_choices += 1,
            _ => (),
        }
    }
    1 << double_choices
}

#[test]
fn all_pairs_of_ordered_three_port_reports() {
    let mut reports = Vec::new();
    for a in 0..3 {
        for l in 0..3 {
            for r in 0..3 {
                reports.push([a, l, r]);
            }
        }
    }
    for readout in 0..8 {
        for &q in &reports {
            for &p in &reports {
                let rows = [q, p];
                assert_eq!(
                    count_mark_strings(&rows, readout),
                    predicted_count(&rows, readout)
                );
            }
        }
    }
}

#[test]
fn six_lines_have_nonuniform_mark_multiplicity() {
    let rows = [
        [0, 3, 4],
        [0, 5, 6],
        [1, 3, 5],
        [1, 4, 6],
        [2, 3, 6],
        [2, 4, 5],
    ];
    let mut counts = [[0; 7]; 8];
    let mut sums = [0; 8];
    for readout in 0..128 {
        let count = count_mark_strings(&rows, readout);
        assert_eq!(count, predicted_count(&rows, readout));
        let b = readout & 7;
        if count != 0 {
            counts[b][count.ilog2() as usize] += 1;
        }
        sums[b] += count;
    }
    for b in 0..8 {
        if b == 0 || b == 7 {
            assert_eq!(counts[b], [0, 0, 0, 4, 0, 0, 1]);
            assert_eq!(sums[b], 96);
        } else {
            assert_eq!(counts[b], [0; 7]);
            assert_eq!(sums[b], 0);
        }
    }
}

#[test]
fn repeated_row_keeps_readouts_and_multiplies_histories() {
    for n in 0..=10 {
        let rows = vec![[0, 1, 1]; n];
        assert_eq!(count_mark_strings(&rows, 2), 1 << n);
        assert_eq!(count_mark_strings(&rows, 1), 1 << n);
        assert_eq!(count_mark_strings(&rows, 0), usize::from(n == 0));
    }
}

fn count_by_forced_masks(rows: &[Row], readout: usize) -> usize {
    let mut force_left = 0;
    let mut force_right = 0;
    for (i, &q) in rows.iter().enumerate() {
        let left = accepts_mark(q, readout, false);
        let right = accepts_mark(q, readout, true);
        if !left && !right {
            return 0;
        }
        if !left {
            force_right |= 1usize << i;
        }
        if !right {
            force_left |= 1usize << i;
        }
    }
    (0..1usize << rows.len())
        .filter(|m| m & force_right == force_right && m & force_left == 0)
        .count()
}

#[test]
fn repeating_negation_gadgets_changes_mark_counts_per_pole() {
    let main = [0, 0, 1];
    let gadget = [
        [0, 2, 1],
        [0, 4, 5],
        [0, 6, 7],
        [2, 4, 6],
        [2, 5, 7],
        [3, 4, 7],
        [3, 5, 6],
    ];
    let mut one = vec![main];
    one.extend(gadget);
    let mut three = one.clone();
    three.extend(gadget);
    three.extend(gadget);
    let mut totals = [[0; 3]; 2];
    for r in 0..256 {
        let compact = count_mark_strings(&one, r);
        let compiled = count_by_forced_masks(&three, r);
        assert_eq!(compact > 0, compiled > 0);
        if compact > 0 {
            let pole = r & 1;
            let bits = [
                pole,
                1 - pole,
                pole,
                pole,
                1 - pole,
                1 - pole,
                1 - pole,
                1 - pole,
            ];
            let best = bits
                .into_iter()
                .enumerate()
                .fold(0, |env, (i, bit)| env | (bit << i));
            for &row in &three {
                for right in [false, true] {
                    assert!(!accepts_mark(row, r, right) || accepts_mark(row, best, right));
                }
            }
            if r == best {
                assert_eq!(compact, 64);
                assert_eq!(compiled, 262144);
            }
        }
        totals[r & 1][0] += usize::from(compiled > 0);
        totals[r & 1][1] += compact;
        totals[r & 1][2] += compiled;
    }
    assert_eq!(totals, [[5, 96, 264192]; 2]);
}

#[test]
fn deduplicating_side_units_preserves_every_assignment_on_the_declared_domain() {
    // Signed literals are 1-based. The third variable is free on this entire family.
    let clauses = [
        vec![1],
        vec![-1],
        vec![2],
        vec![-2],
        vec![1, -1],
        vec![2, -2],
    ];
    for a in &clauses {
        for b in &clauses {
            for c in &clauses {
                let original = [a, b, c];
                let mut units: Vec<i32> = original
                    .iter()
                    .filter(|clause| clause.len() == 1)
                    .map(|clause| clause[0])
                    .collect();
                units.sort_unstable();
                units.dedup();
                for readout in 0..8 {
                    let holds = |lit: i32| {
                        (value(readout, lit.unsigned_abs() as usize - 1) == 1) == (lit > 0)
                    };
                    assert_eq!(
                        original
                            .iter()
                            .all(|clause| clause.iter().copied().any(holds)),
                        units.iter().copied().all(holds)
                    );
                }
            }
        }
    }
}

#[test]
fn two_distinct_flag_assignments_for_one_repeated_positive_literal() {
    let mut counts = [0; 2];
    for x in [false, true] {
        for f0 in [false, true] {
            for f1 in [false, true] {
                // Input, two flags and three distinct reference ports all read at zero.
                let tests = [[x, false, !f0], [x, f0, !f1], [f1, false, false]];
                if tests.iter().all(|[a, b, c]| a != b || a != c) {
                    counts[usize::from(x)] += 1;
                    assert!(f1);
                }
            }
        }
    }
    assert_eq!(counts, [0, 2]);
}
