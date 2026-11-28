use std::collections::BTreeSet;

type Action = Vec<usize>;

fn shear(state: usize, target: usize) -> usize {
    let source_bit = (state >> (target + 1)) & 1;
    state ^ (source_bit << target)
}

fn starts(board: usize, start: usize, width: usize) -> Vec<usize> {
    if start + width > board || width < 2 {
        return Vec::new();
    }
    (start..start + width - 1).collect()
}

fn generated(board: usize, indices: &[usize]) -> BTreeSet<Action> {
    let identity: Action = (0..1 << board).collect();
    let mut seen = BTreeSet::from([identity.clone()]);
    let mut frontier = vec![identity];
    while let Some(action) = frontier.pop() {
        for &j in indices {
            let next: Action = action.iter().map(|&v| shear(v, j)).collect();
            if seen.insert(next.clone()) {
                frontier.push(next);
            }
        }
    }
    seen
}

// Fill the strictly upper triangle of the window independently, then apply
// the resulting matrix to every binary column. Outside a fitting window the
// matrix is the identity, as is the entire action for a window that overflows.
fn matrices(board: usize, start: usize, width: usize) -> BTreeSet<Action> {
    let mut entries = Vec::new();
    if start + width <= board {
        for i in start..start + width {
            for j in i + 1..start + width {
                entries.push((i, j));
            }
        }
    }
    (0..1 << entries.len())
        .map(|mask: usize| {
            (0..1 << board)
                .map(|v| {
                    let mut out = v;
                    for (k, &(i, j)) in entries.iter().enumerate() {
                        if mask & (1 << k) != 0 && v & (1 << j) != 0 {
                            out ^= 1 << i;
                        }
                    }
                    out
                })
                .collect()
        })
        .collect()
}

fn commute(first: &Action, second: &Action) -> bool {
    (0..first.len()).all(|v| first[second[v]] == second[first[v]])
}

#[test]
fn all_window_pairs_through_four_bits() {
    let mut pairs = 0;
    for board in 0..=4 {
        let mut windows = Vec::new();
        for start in 0..=board + 1 {
            for width in 0..=board + 1 {
                let indices = starts(board, start, width);
                let actions = matrices(board, start, width);
                assert_eq!(
                    generated(board, &indices),
                    actions,
                    "{board} {start} {width}"
                );
                windows.push((indices, actions));
            }
        }
        for (left, a) in &windows {
            for (right, b) in &windows {
                let no_neighbours = left
                    .iter()
                    .all(|i| right.iter().all(|j| i.abs_diff(*j) != 1));
                let all_commute = a.iter().all(|x| b.iter().all(|y| commute(x, y)));
                assert_eq!(all_commute, no_neighbours, "{board} {left:?} {right:?}");
                pairs += 1;
            }
        }
    }
    assert_eq!(pairs, 2274);
}

#[test]
fn shared_coordinate_carries_the_bit() {
    // Physical coordinates are numbered from the least significant bit.
    assert_eq!(shear(shear(4, 1), 0), 7);
    assert_eq!(shear(shear(4, 0), 1), 6);
    let same_two_cells = matrices(3, 0, 2);
    assert_eq!(same_two_cells.len(), 2);
    assert!(same_two_cells
        .iter()
        .all(|x| same_two_cells.iter().all(|y| commute(x, y))));
    assert_eq!(matrices(3, 2, 2), BTreeSet::from([(0..8).collect()]));
}
