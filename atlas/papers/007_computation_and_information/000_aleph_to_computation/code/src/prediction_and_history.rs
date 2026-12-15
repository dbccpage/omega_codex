// Independent finite controls for the prediction, history and rule-stage models.
use std::collections::BTreeSet;

fn evolve(mut cells: Vec<bool>, steps: usize, periodic: bool) -> Vec<bool> {
    for _ in 0..steps {
        let width = cells.len();
        cells = (0..width)
            .map(|i| {
                let left = if i > 0 {
                    cells[i - 1]
                } else {
                    periodic && cells[width - 1]
                };
                let right = if i + 1 < width {
                    cells[i + 1]
                } else {
                    periodic && cells[0]
                };
                left ^ right
            })
            .collect();
    }
    cells
}

#[test]
fn changing_either_endpoint_changes_the_dyadic_answer() {
    // All 512 assignments to the nine cells visible at t = 4.
    for seed in 0..512 {
        let cells: Vec<bool> = (0..9).map(|bit| seed & (1 << bit) != 0).collect();
        let actual = evolve(cells.clone(), 4, false)[4];
        assert_eq!(actual, cells[0] ^ cells[8]);
        for j in 0..9 {
            let mut changed = cells.clone();
            changed[j] = !changed[j];
            assert_eq!(evolve(changed, 4, false)[4] != actual, j == 0 || j == 8);
        }
    }
}

#[test]
fn eight_cell_ring_needs_zero_queries_at_four() {
    for seed in 0..256 {
        let ring = (0..8).map(|bit| seed & (1 << bit) != 0).collect();
        assert_eq!(evolve(ring, 4, true), vec![false; 8]);
    }
    // Distinguish paths that hit a fixed zero boundary from an integer-line light cone.
    assert_eq!(
        evolve(vec![true, false, false, false], 2, false),
        [true, false, true, false]
    );
}

fn fire_swap(word: &mut [u8], pos: usize) -> bool {
    if word.get(pos..pos + 2) != Some(b"01") {
        return false;
    }
    word.swap(pos, pos + 1);
    true
}

#[test]
fn endpoint_and_label_counts_can_agree_while_costs_differ() {
    let run = |order: [usize; 2], surcharge: usize| {
        let mut word = *b"0101";
        let mut price = 0;
        for pos in order {
            price += 1 + if pos == 2 && word[0] == b'1' {
                surcharge
            } else {
                0
            };
            assert!(fire_swap(&mut word, pos));
        }
        (word, price)
    };
    assert_eq!(run([0, 2], 0), run([2, 0], 0));
    assert_eq!(run([0, 2], 1), (*b"1010", 3));
    assert_eq!(run([2, 0], 1), (*b"1010", 2));
}

fn schedule_list(cap: usize, depth: usize) -> Vec<Vec<usize>> {
    let mut words = vec![vec![]];
    let mut frontier = vec![vec![]];
    for _ in 0..depth {
        let mut next = Vec::new();
        for word in frontier {
            for label in 0..=cap {
                let mut longer = word.clone();
                longer.push(label);
                next.push(longer);
            }
        }
        words.extend(next.iter().cloned());
        frontier = next;
    }
    words
}

#[test]
fn finite_stages_cover_the_chosen_descriptions() {
    for b in 0usize..=3 {
        let words = schedule_list(b, b);
        let as_set: BTreeSet<_> = words.iter().cloned().collect();
        let expected: usize = (0..=b).map(|n| (b + 1).pow(n as u32)).sum();
        assert_eq!(as_set.len(), expected);
        assert_eq!(words.len(), expected);
        assert!(as_set.contains(&vec![]));
        assert!(!as_set.contains(&vec![b + 1]));
        assert!(!as_set.contains(&vec![0; b + 1]));
        let next: BTreeSet<_> = schedule_list(b + 1, b + 1).into_iter().collect();
        assert!(as_set.is_subset(&next));
        // Interpret a label by adding its value. A rule here selects the largest enabled label.
        let mut descriptions = 0;
        let mut reached = BTreeSet::new();
        for rule in 0..=b {
            for seed in 0..=b {
                for word in &words {
                    descriptions += 1;
                    if word.iter().all(|&a| a <= rule) {
                        reached.insert(seed + word.iter().sum::<usize>());
                    }
                }
            }
        }
        assert_eq!(descriptions, (b + 1) * (b + 1) * expected);
        assert_eq!(reached, (0..=b + b * b).collect());
    }
}
