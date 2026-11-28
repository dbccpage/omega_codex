#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Table([[u32; 2]; 2]);

impl Table {
    fn marginals(self) -> ([u32; 2], [u32; 2]) {
        let [[a, b], [c, d]] = self.0;
        ([a + b, c + d], [a + c, b + d])
    }

    fn agreement(self) -> u32 {
        self.0[0][0] + self.0[1][1]
    }
}

#[test]
fn enumerate_every_fair_pair_table() {
    for margin in 0..=12 {
        let mut agreements = Vec::new();
        for a in 0..=margin {
            for b in 0..=margin {
                for c in 0..=margin {
                    for d in 0..=margin {
                        let table = Table([[a, b], [c, d]]);
                        if table.marginals() == ([margin; 2], [margin; 2]) {
                            assert_eq!(table.0, [[a, margin - a], [margin - a, a]]);
                            agreements.push(table.agreement());
                        }
                    }
                }
            }
        }
        assert_eq!(agreements, (0..=margin).map(|k| 2 * k).collect::<Vec<_>>());
    }
}

#[test]
fn classical_control_has_unit_raw_defect() {
    let correlated = Table([[2, 0], [0, 2]]);
    let independent = Table([[1, 1], [1, 1]]);
    assert_eq!(correlated.marginals(), independent.marginals());
    assert_eq!((correlated.agreement(), independent.agreement()), (4, 2));
    let numerator: u32 = correlated.0.iter().flatten().zip(independent.0.iter().flatten())
        .map(|(&a, &b)| a.abs_diff(b)).sum();
    assert_eq!(numerator, 4); // Both tables have total four.
}
