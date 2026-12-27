use std::collections::{BTreeMap, BTreeSet};

#[test]
fn memory_until_handoff() {
    let mut single_license = BTreeSet::new();
    for shift in [2, 3] {
        for steps in 0..=2 {
            single_license.insert(steps * shift % 6);
        }
    }
    assert_eq!(single_license, BTreeSet::from([0, 2, 3, 4]));
    for (shifts, widths) in [(vec![2usize], [1, 2, 3, 3]), (vec![2, 3], [1, 3, 5, 6])] {
        let mut positions = vec![0];
        for width in widths {
            let profiles: BTreeSet<Vec<_>> = (0u32..64)
                .map(|register| positions.iter().map(|i| (register >> i) & 1).collect())
                .collect();
            assert_eq!(profiles.len(), 1 << width);
            let mut longer = positions.clone();
            for p in &positions {
                longer.extend(shifts.iter().map(|s| (p + s) % 6));
            }
            positions = longer;
        }
    }
}

#[test]
fn attribution_on_three_paths() {
    // Index every possible observation by the location of the flipped comparison (6 = clean).
    let mut reports = BTreeMap::<u32, Vec<(u32, u32)>>::new();
    for bits in 0u32..32 {
        let start = bits & 1;
        let end = (bits >> 1) & 1;
        let mut truths = 0;
        let mut incoming = 0;
        for desk in 0..3 {
            let mid = (bits >> (desk + 2)) & 1;
            incoming |= (start ^ mid) << desk;
            truths |= (start ^ mid) << (2 * desk);
            truths |= (end ^ mid) << (2 * desk + 1);
        }
        for fault in 0..=6 {
            let report = if fault == 6 {
                truths
            } else {
                truths ^ (1 << fault)
            };
            reports.entry(report).or_default().push((fault, incoming));
        }
    }
    let separates = |states: &[(u32, u32)], panel: u32| {
        let mut classes = BTreeMap::new();
        states
            .iter()
            .all(|&(fault, incoming)| *classes.entry(incoming & panel).or_insert(fault) == fault)
    };
    let mut responsive_cost = 0;
    for (&report, states) in &reports {
        let parities: Vec<_> = (0..3)
            .map(|i| ((report >> (2 * i)) & 3).count_ones() % 2)
            .collect();
        let majority = u32::from(parities.iter().sum::<u32>() >= 2);
        let desk = parities.iter().position(|&p| p != majority);
        for &(fault, _) in states {
            assert_eq!(desk, (fault < 6).then_some((fault / 2) as usize));
        }
        let cost = (0u32..8)
            .filter(|&p| separates(states, p))
            .map(u32::count_ones)
            .min()
            .unwrap();
        responsive_cost = responsive_cost.max(cost);
    }
    assert_eq!(responsive_cost, 1);
    let fixed = (0u32..8).filter(|&p| reports.values().all(|states| separates(states, p)));
    assert_eq!(fixed.map(u32::count_ones).min(), Some(3));
}

#[test]
fn stopping_before_evidence() {
    let payoff = |cap: i32, first: i32| if first <= cap { 3 - first } else { -cap };
    let mut weighted_columns = [0; 3];
    for (cap, weight) in [4, 2, 3].into_iter().enumerate() {
        let regrets = [1, 2, 3].map(|first| {
            let informed = (0..=2).map(|c| payoff(c, first)).max().unwrap();
            informed - payoff(cap as i32, first)
        });
        assert_eq!(regrets.iter().max(), Some(&2));
        assert_eq!(
            regrets
                .iter()
                .zip([3, 2, 4])
                .map(|(r, q)| r * q)
                .sum::<i32>(),
            8
        );
        for (total, regret) in weighted_columns.iter_mut().zip(regrets) {
            *total += weight * regret;
        }
    }
    assert_eq!(weighted_columns, [8, 8, 8]);
    for h in 1u32..=8 {
        for v in i64::from(h.max(2))..=12 {
            let denominator = v.pow(h);
            let mut policy = vec![];
            let mut previous = 0;
            for t in 0..h {
                let cumulative = i64::from(h) * (v - 1).pow(h - 1 - t) * v.pow(t);
                policy.push(cumulative - previous);
                previous = cumulative;
            }
            policy.push(denominator - previous);
            let mut cases: Vec<_> = (1..=h).map(|d| (v - 1).pow(d - 1) * v.pow(h - d)).collect();
            cases.push((v - 1).pow(h));
            assert!(policy.iter().all(|&w| w >= 0));
            assert_eq!(policy.iter().sum::<i64>(), denominator);
            assert_eq!(cases.iter().sum::<i64>(), denominator);
            let mut columns = vec![0; cases.len()];
            let value = i64::from(h) * (v - 1).pow(h);
            for (t, &weight) in policy.iter().enumerate() {
                let mut average = 0;
                for (index, &frequency) in cases.iter().enumerate() {
                    let date = index + 1;
                    let utility = |cap: usize| {
                        if date <= cap {
                            v - date as i64
                        } else {
                            -(cap as i64)
                        }
                    };
                    let regret = (0..=h as usize).map(utility).max().unwrap() - utility(t);
                    average += frequency * regret;
                    columns[index] += weight * regret;
                }
                assert_eq!(average, value);
            }
            assert!(columns.iter().all(|&total| total == value));
        }
    }
}

#[test]
fn council_withdrawals() {
    for copies in 0u32..16 {
        let mut survives_joint_one = true;
        let mut survives_one_of_each = true;
        for losses in 0u32..16 {
            let has_return = (0..4).any(|pair| {
                copies & (1 << pair) != 0
                    && losses & (1 << (pair / 2)) == 0
                    && losses & (1 << (2 + pair % 2)) == 0
            });
            if losses.count_ones() <= 1 {
                survives_joint_one &= has_return;
            }
            if (losses & 3).count_ones() <= 1 && (losses >> 2).count_ones() <= 1 {
                survives_one_of_each &= has_return;
            }
        }
        let has_matching = copies & 0b1001 == 0b1001 || copies & 0b0110 == 0b0110;
        assert_eq!(survives_joint_one, has_matching);
        assert_eq!(survives_one_of_each, copies == 15);
    }
    for mut assignment in 0..3usize.pow(6) {
        let mut counts = [0; 3];
        let ballots: Vec<_> = (0..6)
            .map(|_| {
                let remedy = assignment % 3;
                assignment /= 3;
                counts[remedy] += 1;
                remedy
            })
            .collect();
        let least = (0u32..64)
            .filter(|withdrawn| {
                let surviving: BTreeSet<_> = ballots
                    .iter()
                    .enumerate()
                    .filter(|(role, _)| withdrawn & (1 << role) == 0)
                    .map(|(_, remedy)| remedy)
                    .collect();
                surviving.len() < 3
            })
            .map(u32::count_ones)
            .min();
        assert_eq!(least.as_ref(), counts.iter().min());
    }
}

fn dictionaries(prefix: &mut Vec<u8>, result: &mut Vec<Vec<u8>>) {
    if prefix.len() == 6 {
        result.push(prefix.clone());
        return;
    }
    for label in 0..6 {
        if !prefix.contains(&label) {
            prefix.push(label);
            dictionaries(prefix, result);
            prefix.pop();
        }
    }
}

#[test]
fn agreeing_on_referents() {
    let mut maps = Vec::new();
    dictionaries(&mut Vec::new(), &mut maps);
    assert_eq!(maps.len(), 720);
    for (categories, expected) in [
        (vec![0b000111, 0b001111], 3),
        (vec![0b000111, 0b001111, 0b011001], 4),
        (vec![1, 2, 4, 8, 16, 32], 5),
    ] {
        let sufficient: BTreeSet<u32> = (0u32..64)
            .filter(|anchors| {
                let mut observations = BTreeMap::new();
                maps.iter().all(|map| {
                    let replies: Vec<_> = map
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| anchors & (1 << i) != 0)
                        .map(|(_, &receiver)| receiver)
                        .collect();
                    let translated: Vec<u32> = categories
                        .iter()
                        .map(|set| {
                            map.iter()
                                .enumerate()
                                .filter(|(i, _)| set & (1 << i) != 0)
                                .fold(0, |bits, (_, receiver)| bits | (1 << receiver))
                        })
                        .collect();
                    observations
                        .entry(replies)
                        .or_insert_with(|| translated.clone())
                        == &translated
                })
            })
            .collect();
        assert_eq!(
            sufficient.iter().copied().map(u32::count_ones).min(),
            Some(expected)
        );
        let insufficient: Vec<_> = (0u32..64).filter(|m| !sufficient.contains(m)).collect();
        for erasures in 0u32..=2 {
            let radix = erasures + 2;
            // Counts above f+1 survive every allowed erasure and can be truncated.
            let least = (0..radix.pow(6))
                .filter_map(|mut panel| {
                    let counts: Vec<_> = (0..6)
                        .map(|_| {
                            let count = panel % radix;
                            panel /= radix;
                            count
                        })
                        .collect();
                    let loses_task = insufficient.iter().any(|remaining| {
                        let erase_cost: u32 = counts
                            .iter()
                            .enumerate()
                            .filter(|(i, _)| remaining & (1 << i) == 0)
                            .map(|(_, count)| count)
                            .sum();
                        erase_cost <= erasures
                    });
                    (!loses_task).then(|| counts.iter().sum::<u32>())
                })
                .min();
            let k = erasures + 1;
            let largest = 6 - expected;
            let claimed = (k * expected).min(largest * (k / 2) + expected * k.div_ceil(2));
            assert_eq!(least, Some(claimed));
        }
    }
}

#[test]
fn reopening_a_retry_window() {
    for (window, expected) in [(0b111111, 15), (0b000011, 4), (0b001111, 11)] {
        let profiles: BTreeSet<Vec<_>> = (0u32..64)
            .filter(|s| s.count_ones() == 2)
            .map(|s| {
                (0..6)
                    .filter(|i| window & (1 << i) != 0)
                    .map(|i| s & (1 << i) != 0)
                    .collect()
            })
            .collect();
        assert_eq!(profiles.len(), expected);
    }
}
