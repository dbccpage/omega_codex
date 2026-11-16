fn signs(mut index: usize) -> [i64; 4] {
    std::array::from_fn(|_| {
        let sign = if index % 2 == 0 { -1 } else { 1 };
        index /= 2;
        sign
    })
}

#[test]
fn all_four_context_tables_are_reproduced_and_negative_mass_is_sharp() {
    let cyclic_signs = [[1, 1], [1, -1]];
    let states: Vec<_> = (0..16).map(signs).collect();
    let mut comparisons = 0;
    for denominator in 1_i64..=32 {
        for numerator in 0..=denominator {
            // Compute the signed extension through pair characters.
            let weights: Vec<_> = states
                .iter()
                .map(|state| {
                    let [a, b, c, d] = *state;
                    denominator + numerator * (a * (c + d) + b * (c - d))
                })
                .collect();
            assert_eq!(weights.iter().sum::<i64>(), 16 * denominator);
            for x in 0..2 {
                for y in 0..2 {
                    for a in [-1, 1] {
                        for b in [-1, 1] {
                            let observed: i64 = states
                                .iter()
                                .zip(&weights)
                                .filter(|(state, _)| state[x] == a && state[2 + y] == b)
                                .map(|(_, weight)| weight)
                                .sum();
                            let target = 4 * (denominator + numerator * a * b * cyclic_signs[x][y]);
                            assert_eq!(observed, target);
                            assert!(observed >= 0);
                        }
                    }
                    comparisons += 1;
                }
            }
            let negative: i64 = weights.iter().map(|weight| 0.max(-weight)).sum();
            // On deterministic assignments S is either +2 or -2. If their
            // aggregate masses are t+ and t-, normalization and the target
            // correlation fix t+ + t- and 2(t+ - t-), hence t- exactly.
            let mass_negative_sector = (2 * (16 * denominator) - 64 * numerator) / 4;
            assert_eq!(negative, 0.max(-mass_negative_sector));
            assert_eq!(
                weights.iter().all(|&w| w >= 0),
                2 * numerator <= denominator
            );
        }
    }
    assert_eq!(comparisons, 2240);
}

#[test]
fn the_canonical_section_can_be_negative_when_the_same_reports_have_a_positive_lift() {
    let states = (0..16).map(signs).collect::<Vec<_>>();
    let section = states
        .iter()
        .map(|[a, b, c, d]| 1 + (a + b) * (c + d))
        .collect::<Vec<_>>();
    let positive = states
        .iter()
        .map(|z| if z.iter().all(|&v| v == z[0]) { 8 } else { 0 })
        .collect::<Vec<i64>>();
    assert_eq!(section.iter().sum::<i64>(), 16);
    assert_eq!(positive.iter().sum::<i64>(), 16);
    assert_eq!(section.iter().map(|&w| 0.max(-w)).sum::<i64>(), 6);
    assert!(positive.iter().all(|&w| w >= 0));
    for x in 0..2 {
        for y in 0..2 {
            for a in [-1, 1] {
                for b in [-1, 1] {
                    let sum = |weights: &[i64]| -> i64 {
                        states
                            .iter()
                            .zip(weights)
                            .filter(|(z, _)| z[x] == a && z[2 + y] == b)
                            .map(|(_, w)| w)
                            .sum()
                    };
                    assert_eq!(sum(&section), sum(&positive));
                }
            }
        }
    }
}
