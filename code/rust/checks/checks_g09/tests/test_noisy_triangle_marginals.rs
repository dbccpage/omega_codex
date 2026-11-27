#[test]
fn inequality_certificate_matches_direct_positive_bit_assignment_aggregation() {
    let mut cases = 0;
    for d in 1_i32..=6 {
        let mut direct = std::collections::BTreeSet::new();
        // A positive extension may be averaged with its global bit flip.
        // Enumerate the masses of the four complementary pairs.
        let patterns = (0..4)
            .map(|k| {
                let a = k & 1;
                let b = (k >> 1) & 1;
                [a, a ^ b, b]
            })
            .collect::<Vec<_>>();
        for a in 0..=2 * d {
            for b in 0..=2 * d - a {
                for c in 0..=2 * d - a - b {
                    let weights = [a, b, c, 2 * d - a - b - c];
                    let edges: [i32; 3] = std::array::from_fn(|i| {
                        weights.iter().zip(&patterns).map(|(w, p)| w * p[i]).sum()
                    });
                    direct.insert(edges);
                }
            }
        }
        for p in 0..=d {
            for q in 0..=d {
                for r in 0..=d {
                    let criterion = p <= q + r && q <= p + r && r <= p + q && p + q + r <= 2 * d;
                    assert_eq!(criterion, direct.contains(&[2 * p, 2 * q, 2 * r]));
                    if criterion {
                        let masses = [2 * d - p - q - r, p + q - r, q + r - p, p + r - q];
                        let mut total = 0;
                        let mut singles = [0; 3];
                        let mut differences = [0; 3];
                        for (k, mass) in masses.into_iter().enumerate() {
                            assert!(mass >= 0);
                            let a = (k & 1) as i32;
                            let b = ((k >> 1) & 1) as i32;
                            for flip in [0, 1] {
                                let [x, y, z] = [flip, a ^ flip, b ^ flip];
                                total += mass;
                                for (i, bit) in [x, y, z].into_iter().enumerate() {
                                    singles[i] += bit * mass;
                                }
                                for (i, bit) in [x ^ y, y ^ z, x ^ z].into_iter().enumerate() {
                                    differences[i] += bit * mass;
                                }
                            }
                        }
                        assert_eq!(
                            (total, singles, differences),
                            (4 * d, [2 * d; 3], [4 * p, 4 * q, 4 * r])
                        );
                    }
                    cases += 1;
                }
            }
        }
    }
    assert_eq!(cases, 783);
}

#[test]
fn full_support_can_hide_failure_of_positive_gluing() {
    // For p/d = 3/4 each disagreement cell has numerator 3 and
    // each agreement cell has numerator 1 at common scale 8.
    let cells = [1, 3, 3, 1];
    assert!(cells.into_iter().all(|v| v > 0));
    assert_eq!(cells[0] + cells[1], 4);
    assert_eq!(cells[0] + cells[2], 4);
    assert!(3 * (cells[1] + cells[2]) > 2 * cells.iter().sum::<i32>());
}
