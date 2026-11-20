use std::collections::{BTreeMap, BTreeSet};

#[test]
fn audit_returns_on_the_eight_case_register() {
    let warranted = 0b0001_0111_u8;
    let actual_grants = 0b0001_1011_u8;
    let disclosed = (1 << 3) | (1 << 4);
    let mut pooled = BTreeSet::new();
    let mut by_docket = BTreeSet::new();
    let mut after_lookups = BTreeSet::new();
    for grants in 0..=u8::MAX {
        if grants.count_ones() != 4 {
            continue;
        }
        let eligible = (grants & warranted).count_ones();
        pooled.insert(eligible);
        if (grants & 0b1111).count_ones() != 3 {
            continue;
        }
        by_docket.insert(eligible);
        if grants & disclosed == actual_grants & disclosed {
            after_lookups.insert(eligible);
        }
    }
    assert_eq!(pooled, BTreeSet::from([0, 1, 2, 3, 4]));
    assert_eq!(by_docket, BTreeSet::from([2, 3, 4]));
    assert_eq!(after_lookups, BTreeSet::from([3]));
    assert_eq!(warranted & actual_grants, 0b0001_0011);
}

#[test]
fn losing_a_signer_and_an_archive() {
    // Rows are signers A, B, C. Each bit names one of X, Y, Z.
    let layouts = [[0b011_u8, 0b001, 0b100], [0b110, 0b001, 0b001]];
    for (index, layout) in layouts.iter().enumerate() {
        assert_eq!(layout.map(u8::count_ones), [2, 1, 1]);
        let loads = [1, 2, 4].map(|bit| layout.iter().filter(|&&row| row & bit != 0).count());
        assert_eq!(loads, [2, 1, 1]);
        let mut losses = Vec::new();
        for signer in 0..3 {
            for archive in 0..3 {
                let survives = layout
                    .iter()
                    .enumerate()
                    .any(|(row, copies)| row != signer && copies & !(1 << archive) != 0);
                if !survives {
                    losses.push((signer, archive));
                }
            }
        }
        let expected = if index == 0 { vec![] } else { vec![(0, 0)] };
        assert_eq!(losses, expected);
    }
}

fn permutations(labels: &mut [u8; 6], index: usize, output: &mut Vec<[u8; 6]>) {
    if index == labels.len() {
        output.push(*labels);
        return;
    }
    for next in index..labels.len() {
        labels.swap(index, next);
        permutations(labels, index + 1, output);
        labels.swap(index, next);
    }
}

#[test]
fn fixed_and_adaptive_requests_for_the_same_dictionary() {
    let mut dictionaries = Vec::new();
    permutations(&mut [0, 1, 2, 3, 4, 5], 0, &mut dictionaries);
    assert_eq!(dictionaries.len(), 720);
    let required = [0b000111_u8, 0b001111, 0b011001];
    let mut sufficient = [false; 64];
    for (mask, entry) in sufficient.iter_mut().enumerate() {
        let mut transcripts = BTreeMap::new();
        *entry = dictionaries.iter().all(|mapping| {
            let observed: Vec<_> = (0..6)
                .filter(|i| mask & (1 << i) != 0)
                .map(|i| mapping[i])
                .collect();
            let answers = required.map(|set| {
                (0..6)
                    .filter(|i| set & (1 << i) != 0)
                    .fold(0u8, |targets, i| targets | (1 << mapping[i]))
            });
            transcripts
                .insert(observed, answers)
                .is_none_or(|old| old == answers)
        });
    }

    // Renaming all receiver labels preserves the task, so the set of delivered
    // source labels determines each continuation cost.
    let mut price = [[0usize; 64]; 3];
    for losses in 0..=2 {
        for known in (0..64).rev() {
            if sufficient[known] {
                continue;
            }
            let erased = if losses == 0 {
                0
            } else {
                price[losses - 1][known]
            };
            price[losses][known] = (0..6)
                .filter(|i| known & (1 << i) == 0)
                .map(|i| 1 + erased.max(price[losses][known | (1 << i)]))
                .min()
                .unwrap();
        }
    }
    assert_eq!(price.map(|layer| layer[0]), [4, 5, 6]);

    // Three copies per label suffice to survive two erasures. Truncating a
    // larger multiplicity to three preserves the same possible missing labels.
    let mut best = usize::MAX;
    for panel in 0usize..4usize.pow(6) {
        let copies = [0, 1, 2, 3, 4, 5].map(|i| (panel >> (2 * i)) & 3);
        let works = (0..64).all(|missing| {
            let erasures: usize = (0..6)
                .filter(|i| missing & (1 << i) != 0)
                .map(|i| copies[i])
                .sum();
            erasures > 2 || sufficient[63 ^ missing]
        });
        if works {
            best = best.min(copies.iter().sum());
        }
    }
    assert_eq!(best, 10);
}

#[test]
fn binary_replies_for_three_singleton_dockets() {
    let functions: Vec<_> = (0u8..8)
        .map(|table| {
            let mut served = 0u8;
            for docket in 0..3 {
                let mut decoder = [None; 2];
                let works = (0..3).all(|label| {
                    let reply = ((table >> label) & 1) as usize;
                    let target = label == docket;
                    decoder[reply]
                        .replace(target)
                        .is_none_or(|old| old == target)
                });
                if works {
                    served |= 1 << docket;
                }
            }
            served
        })
        .collect();
    assert!(functions.iter().all(|mask| mask.count_ones() <= 1));
    assert!(functions.contains(&1) && functions.contains(&2) && functions.contains(&4));
}

fn regret(case: usize, start: bool, again: bool) -> i64 {
    let oracle = [2, 1, 0][case];
    let mut net = 0;
    if start {
        net -= 1;
        if case == 0 {
            net += 3;
        } else if again {
            net -= 1;
            if case == 1 {
                net += 3;
            }
        }
    }
    oracle - net
}

#[test]
fn stopping_with_disclosure_saddle_certificates() {
    let scale = 20;
    for reveal in 0..=scale {
        let blank = scale - reveal;
        // Eight entrant policies choose independently on a blank, on a date-two
        // disclosure and on an empty-case disclosure. Policy eight never starts.
        let rows: Vec<[i64; 3]> = (0..=8)
            .map(|policy| {
                [0, 1, 2].map(|case| {
                    let start = policy != 8;
                    let follow_blank = policy & 1 != 0;
                    let follow_revelation = policy & (1 << case) != 0;
                    blank * regret(case, start, follow_blank)
                        + reveal * regret(case, start, follow_revelation)
                })
            })
            .collect();
        let (actor, cases, value_num, value_den) = if 4 * reveal <= 3 * scale {
            let den = 9 * scale - 2 * reveal;
            let enter = 5 * scale * blank;
            let follow_blank = scale * (3 * scale - 4 * reveal);
            (
                [den * blank - enter, enter - follow_blank, follow_blank],
                [3 * scale - 2 * reveal, 2 * scale, 4 * scale],
                8 * scale - 4 * reveal,
                den,
            )
        } else {
            ([1, 2, 0], [1, 0, 2], 2, 3)
        };
        // The actor mixes skip, obey disclosures, and obey plus follow blanks.
        let actor_rows = [rows[8], rows[2], rows[3]];
        let actor_total: i64 = actor.iter().sum();
        let case_total: i64 = cases.iter().sum();
        assert!(actor.iter().chain(&cases).all(|&weight| weight >= 0));
        for case in 0..3 {
            let cost: i64 = (0..3).map(|r| actor[r] * actor_rows[r][case]).sum();
            assert!(
                cost * value_den <= scale * actor_total * value_num,
                "q={reveal}/20"
            );
        }
        for row in &rows {
            let cost: i64 = (0..3).map(|c| cases[c] * row[c]).sum();
            assert!(
                cost * value_den >= scale * case_total * value_num,
                "q={reveal}/20"
            );
        }
    }
}
