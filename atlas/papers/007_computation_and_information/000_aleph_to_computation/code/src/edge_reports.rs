// Independent finite checks for edge differences, grouping and sums over edge words.
const PAIRS: [(usize, usize); 6] = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];

fn bit(word: usize, index: usize) -> usize {
    (word >> index) & 1
}

fn differences(tags: usize, edges: &[(usize, usize)]) -> usize {
    edges.iter().enumerate().fold(0, |word, (k, &(a, b))| {
        word | ((bit(tags, a) ^ bit(tags, b)) << k)
    })
}

#[test]
fn path_reconstruction_and_cycle_closure() {
    for n in 0..=9 {
        let edges: Vec<_> = (0..n).map(|v| (v, v + 1)).collect();
        let mut fibers = vec![[0; 2]; 1 << n];
        for tags in 0..1 << (n + 1) {
            let word = differences(tags, &edges);
            let mut next = bit(tags, 0);
            let mut recovered = next;
            for k in 0..n {
                next ^= bit(word, k);
                recovered |= next << (k + 1);
            }
            assert_eq!(tags, recovered);
            assert_eq!(word.count_ones() as usize % 2, bit(tags, 0) ^ bit(tags, n));
            fibers[word][bit(tags, 0)] += 1;
        }
        assert!(fibers.iter().all(|f| *f == [1, 1]));
    }
}

#[test]
fn all_two_edge_views_match_while_full_tag_existence_differs() {
    let path = [(0, 1), (1, 2), (2, 3)];
    let triangle = [(0, 1), (1, 2), (2, 0)];
    for (edges, expected) in [(path, [2, 6, 6, 2]), (triangle, [4, 0, 12, 0])] {
        let words: Vec<_> = (0..16).map(|tags| differences(tags, &edges)).collect();
        let mut hist = [0; 4];
        for &w in &words {
            hist[w.count_ones() as usize] += 1;
        }
        assert_eq!(hist, expected);
        for i in 0..3 {
            for j in 0..i {
                let mut pair = [0; 4];
                for &w in &words {
                    pair[2 * bit(w, i) + bit(w, j)] += 1;
                }
                assert_eq!(pair, [4; 4]);
            }
        }
    }
}

// Signed weights are allowed in this moment identity. A capacity used for grouping is nonnegative.
#[test]
fn weighted_cuts_preserve_the_two_moment_formulas() {
    for code in 0..3_usize.pow(6) {
        let mut digits = code;
        let weights = PAIRS.map(|_| {
            let w = (digits % 3) as i64 - 1;
            digits /= 3;
            w
        });
        let total: i64 = weights.iter().sum();
        let mut sum = 0;
        let mut centered_squares = 0;
        for mask in 0..16 {
            let load = PAIRS
                .iter()
                .zip(weights)
                .filter(|&(&(a, b), _)| bit(mask, a) != bit(mask, b))
                .map(|(_, w)| w)
                .sum::<i64>();
            sum += load;
            centered_squares += (2 * load - total).pow(2);
        }
        assert_eq!(sum, 8 * total);
        assert_eq!(
            centered_squares,
            16 * weights.iter().map(|w| w * w).sum::<i64>()
        );
    }
}

fn weak_good(n: usize, edges: &[(usize, usize)], tags: usize, degree_bound: usize) -> bool {
    let ones = (0..n).filter(|&v| bit(tags, v) == 1).count();
    let mut capacities = [[0; 2]; 2];
    for &(a, b) in edges {
        if a != b {
            capacities[bit(tags, a)][bit(tags, b)] += 1;
            capacities[bit(tags, b)][bit(tags, a)] += 1;
        }
    }
    let total: usize = capacities.iter().flatten().sum();
    2 * ones.max(n - ones) <= 2 * n && 8 * capacities[0][1] <= 2 * total + n * degree_bound
}

#[test]
fn constant_grouping_passes_the_weak_bound_and_can_fail_as_a_tag() {
    for mask in 0..64 {
        let edges: Vec<_> = PAIRS
            .iter()
            .copied()
            .enumerate()
            .filter(|(i, _)| bit(mask, *i) == 1)
            .map(|(_, e)| e)
            .collect();
        let degree_bound = (0..4)
            .map(|v| edges.iter().filter(|&&(a, b)| v == a || v == b).count())
            .max()
            .unwrap();
        assert!(weak_good(4, &edges, 0, degree_bound));
    }
    let tri = [(0, 1), (1, 2), (2, 0)];
    assert!(weak_good(4, &tri, 0, 2));
    assert!(!(0..16).any(|tags| differences(tags, &tri) == 7));
}

const NODE_WEIGHTS: [[i64; 2]; 4] = [[2, -1], [3, 2], [-1, 4], [1, 3]];

fn vertex_sum(edges: &[(usize, usize)]) -> i64 {
    (0..16)
        .filter(|&tag| edges.iter().all(|&(a, b)| bit(tag, a) != bit(tag, b)))
        .map(|tag| {
            (0..4)
                .map(|v| NODE_WEIGHTS[v][bit(tag, v)])
                .product::<i64>()
        })
        .sum()
}

// Partition into {0,1} and {2,3}. For a crossing edge its left end copies its tag
// into a shared payload bit. Its right end checks inequality with that same bit.
fn group_table(group: usize, edges: &[(usize, usize)], word: usize) -> i64 {
    let mut sum = 0;
    for local in 0..4 {
        let read = |v: usize| bit(local, v % 2);
        let mut payload_pos = 0;
        let mut valid = true;
        for &(a, b) in edges {
            if a / 2 == b / 2 {
                if group == a / 2 {
                    valid &= read(a) != read(b);
                }
            } else {
                let symbol = bit(word, payload_pos);
                payload_pos += 1;
                valid &= if group == 0 {
                    read(a) == symbol
                } else {
                    read(b) != symbol
                };
            }
        }
        if valid {
            let v = 2 * group;
            sum += NODE_WEIGHTS[v][read(v)] * NODE_WEIGHTS[v + 1][read(v + 1)];
        }
    }
    sum
}

#[test]
fn a_shared_word_and_fixed_padding_preserve_the_signed_network_value() {
    let mut independent_copy_errors = 0;
    for mask in 0..64 {
        let edges: Vec<_> = PAIRS
            .iter()
            .copied()
            .enumerate()
            .filter(|(i, _)| bit(mask, *i) == 1)
            .map(|(_, e)| e)
            .collect();
        let width = edges.iter().filter(|&&(a, b)| a / 2 != b / 2).count();
        let z = vertex_sum(&edges);
        for slack in 0..=3 {
            let mut guarded = 0;
            let mut free = 0;
            for word in 0..1 << (width + slack) {
                let v = group_table(0, &edges, word) * group_table(1, &edges, word);
                free += v;
                if word >> width == 0 {
                    guarded += v;
                }
            }
            assert_eq!(guarded, z);
            assert_eq!(free, (1_i64 << slack) * z);
        }
        let independent: i64 = (0..2)
            .map(|g| {
                (0..1 << width)
                    .map(|w| group_table(g, &edges, w))
                    .sum::<i64>()
            })
            .product();
        if independent != z {
            independent_copy_errors += 1;
        }
    }
    assert!(independent_copy_errors > 0);
}
