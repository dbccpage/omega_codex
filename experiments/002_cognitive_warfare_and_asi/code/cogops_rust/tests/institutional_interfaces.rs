use std::collections::{BTreeMap, BTreeSet};

type DeskRow = (usize, usize, Option<usize>);

fn feasible_encoder(rows: &[DeskRow], alphabet: usize) -> bool {
    (0..alphabet.pow(3)).any(|word| {
        let code = [
            word % alphabet,
            word / alphabet % alphabet,
            word / alphabet / alphabet,
        ];
        let mut decoder = BTreeMap::new();
        rows.iter().all(|&(sender, docket, disposition)| {
            *decoder.entry((code[sender], docket)).or_insert(disposition) == disposition
        })
    })
}

#[test]
fn correction_desk() {
    let mut unknown_schedule = Vec::new();
    for grants in 0u8..8 {
        let mut rows = Vec::new();
        for (docket, endpoints) in [[0, 1], [1, 2], [2, 0]].iter().enumerate() {
            for (value, &sender) in endpoints.iter().enumerate() {
                rows.push((
                    sender,
                    docket,
                    (grants & (1 << docket) != 0).then_some(value),
                ));
            }
        }
        let least = (1..=3).find(|&n| feasible_encoder(&rows, n));
        if grants.count_ones() == 1 {
            for &(sender, docket, disposition) in &rows {
                // Only the registrar sees which single docket has the grant.
                unknown_schedule.push((sender, 3 * usize::from(grants) + docket, disposition));
            }
        }
        assert_eq!(least, Some([1, 2, 2, 3][grants.count_ones() as usize]));
        assert_eq!(
            rows.iter().filter(|r| r.2.is_some()).count(),
            2 * grants.count_ones() as usize
        );
        let (sender, docket, disposition) = rows[0];
        rows.push((
            sender,
            docket,
            if disposition.is_some() { None } else { Some(0) },
        ));
        assert!(!(1..=3).any(|n| feasible_encoder(&rows, n)));
    }
    assert_eq!(
        (1..=3).find(|&n| feasible_encoder(&unknown_schedule, n)),
        Some(3)
    );
    for (labels, expected) in [(3usize, 2), (5, 3)] {
        let pairs: Vec<_> = (0..labels)
            .flat_map(|b| (0..b).map(move |a| (a, b)))
            .collect();
        let replies: Vec<u32> = (0u32..1 << labels)
            .map(|word| {
                let mut served = 0;
                for (docket, &(a, b)) in pairs.iter().enumerate() {
                    if (word >> a) & 1 != (word >> b) & 1 {
                        served |= 1 << docket;
                    }
                }
                served
            })
            .collect();
        let all = (1 << pairs.len()) - 1;
        let mut covered = BTreeSet::from([0u32]);
        for feedback_choices in 1..=expected {
            covered = covered
                .iter()
                .flat_map(|previous| replies.iter().map(move |r| previous | r))
                .collect();
            assert_eq!(covered.contains(&all), feedback_choices == expected);
        }
    }
}

fn label(rule: u8, point: u8) -> u32 {
    ((rule & (8 | point)).count_ones()) % 2
}

fn teaches(panel: &[u8], targets: &[u8], erased: Option<usize>) -> bool {
    (0..16).all(|a| {
        (0..a).all(|b| {
            [0, 4].iter().any(|&p| label(a, p) != label(b, p))
                || panel
                    .iter()
                    .enumerate()
                    .any(|(i, &p)| Some(i) != erased && label(a, p) != label(b, p))
                || targets.iter().all(|&p| label(a, p) == label(b, p))
        })
    })
}

fn teaching_price(catalog: &[u8], targets: &[u8], loss: bool) -> Option<usize> {
    (0..=4).find(|&n| {
        (0..catalog.len().pow(n as u32)).any(|mut word| {
            let panel: Vec<_> = (0..n)
                .map(|_| {
                    let point = catalog[word % catalog.len()];
                    word /= catalog.len();
                    point
                })
                .collect();
            teaches(&panel, targets, None)
                && (!loss || (0..n).all(|i| teaches(&panel, targets, Some(i))))
        })
    })
}

#[test]
fn teaching_after_loss() {
    assert_eq!(teaching_price(&[7], &[7], false), Some(1));
    assert_eq!(teaching_price(&[7], &[7], true), Some(2));
    assert_eq!(teaching_price(&[2, 1], &[7], false), Some(2));
    assert_eq!(teaching_price(&[2, 1], &[7], true), Some(4));
    assert_eq!(teaching_price(&[6, 7], &[6, 7], false), Some(2));
    assert_eq!(teaching_price(&[2], &[7], false), None);
    for lost_at in 0..3 {
        let mut panel = vec![];
        for turn in 0..3 {
            let next = if panel.contains(&2) { 1 } else { 2 };
            if turn != lost_at {
                panel.push(next);
            }
            if teaches(&panel, &[7], None) {
                break;
            }
        }
        assert!(teaches(&panel, &[7], None));
    }
}

fn tap_price(stops: &[usize], desks: usize, rounds: usize) -> Option<u32> {
    if stops.len() <= 1 {
        return Some(0);
    }
    if rounds == 0 {
        return None;
    }
    (1u32..1 << desks)
        .filter_map(|taps| {
            let mut groups = BTreeMap::<u32, Vec<usize>>::new();
            for &stop in stops {
                let passed = (1 << (stop - 1)) - 1;
                groups.entry(taps & passed).or_default().push(stop);
            }
            if groups.len() <= 1 {
                return None;
            }
            let tails: Option<Vec<_>> = groups
                .values()
                .map(|s| tap_price(s, desks, rounds - 1))
                .collect();
            Some(taps.count_ones() + tails?.into_iter().max()?)
        })
        .min()
}

#[test]
fn locating_a_stop() {
    let stops: Vec<_> = (1..=8).collect();
    let prices: Vec<_> = (1..=3).map(|r| tap_price(&stops, 7, r)).collect();
    assert_eq!(prices, [Some(7), Some(4), Some(3)]);
    let stopped: Vec<_> = (1..=7).collect();
    let prices: Vec<_> = (1..=3).map(|r| tap_price(&stopped, 7, r)).collect();
    assert_eq!(prices, [Some(6), Some(4), Some(3)]);
    let mut groups = BTreeMap::<usize, Vec<u32>>::new();
    for enabled in 0u32..128 {
        let stop = (0..7).find(|i| enabled & (1 << i) == 0).unwrap_or(7);
        groups.entry(stop).or_default().push(enabled);
    }
    for (stop, vectors) in groups {
        let cheapest = (0u32..128)
            .filter(|mask| {
                vectors
                    .iter()
                    .map(|v| v & mask)
                    .collect::<BTreeSet<_>>()
                    .len()
                    == vectors.len()
            })
            .map(u32::count_ones)
            .min();
        assert_eq!(cheapest, Some(6usize.saturating_sub(stop) as u32));
    }
}

fn audit_price(grants: &[u32], unread: u32, target: impl Fn(u32) -> u32 + Copy) -> u32 {
    if grants.iter().all(|&g| target(g) == target(grants[0])) {
        return 0;
    }
    (0..u32::BITS)
        .filter(|i| unread & (1 << i) != 0)
        .filter_map(|i| {
            let bit = 1 << i;
            let (yes, no): (Vec<_>, Vec<_>) = grants.iter().copied().partition(|g| g & bit != 0);
            if yes.is_empty() || no.is_empty() {
                return None;
            }
            Some(
                1 + audit_price(&yes, unread ^ bit, target).max(audit_price(
                    &no,
                    unread ^ bit,
                    target,
                )),
            )
        })
        .min()
        .expect("distinct target values must differ on an unread grant bit")
}

#[test]
fn matching_warrant_to_mandate() {
    // A permutation of case names preserves both costs. Fix the first a cases as the named answer set.
    for n in 0u32..=6 {
        let universe = (1 << n) - 1;
        for a in 0..=n {
            let answers = (1 << a) - 1;
            for g in 0..=n {
                let grants: Vec<u32> = (0u32..=universe).filter(|x| x.count_ones() == g).collect();
                let totals: BTreeSet<_> =
                    grants.iter().map(|x| (x & answers).count_ones()).collect();
                assert_eq!(totals, ((a + g).saturating_sub(n)..=a.min(g)).collect());
                let expected = if g == 0 || g == n { 0 } else { a.min(n - a) };
                assert_eq!(
                    audit_price(&grants, universe, |g| (g & answers).count_ones()),
                    expected
                );
            }
        }
    }
}

#[test]
fn lookup_prices_with_different_targets_and_starting_records() {
    let warrants = 0b0001_0111;
    let commits = 0b0001_0001;
    let identities = |g: u32| g & warrants;
    let count = |g| identities(g).count_ones();
    let pooled: Vec<_> = (0..=255u32).filter(|g| g.count_ones() == 4).collect();
    let docket: Vec<_> = pooled
        .iter()
        .copied()
        .filter(|g| (g & 0b1111).count_ones() == 3)
        .collect();
    let journal: Vec<_> = docket
        .iter()
        .copied()
        .filter(|g| g & commits == commits)
        .collect();
    assert_eq!((pooled.len(), docket.len(), journal.len()), (70, 16, 3));
    assert_eq!(audit_price(&pooled, 255, count), 4);
    assert_eq!(audit_price(&docket, 255, count), 2);
    assert_eq!(audit_price(&docket, 255, identities), 4);
    assert_eq!(audit_price(&journal, 255, count), 1);
}
