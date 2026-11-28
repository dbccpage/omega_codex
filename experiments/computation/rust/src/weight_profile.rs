fn retained(word: usize, mask: usize, width: usize) -> usize {
    let mut result = 0;
    let mut position = 0;
    for i in 0..width {
        if mask & (1 << i) != 0 {
            result |= ((word >> i) & 1) << position;
            position += 1;
        }
    }
    result
}

fn add_free(bins: &[usize]) -> Vec<usize> {
    let mut next = vec![0; bins.len() + 1];
    for (weight, count) in bins.iter().enumerate() {
        next[weight] += count;
        next[weight + 1] += count;
    }
    next
}

#[test]
fn all_predicates_and_masks() {
    let mut cases = 0;
    for width in 0..=4 {
        for mask in 0..1usize << width {
            let active = mask.count_ones() as usize;
            let free = width - active;
            for predicate in 0..1u64 << (1 << active) {
                let accepts = |w: usize| (predicate >> w) & 1 != 0;
                let mut compact = vec![0; active + 1];
                for w in 0..1usize << active {
                    if accepts(w) {
                        compact[w.count_ones() as usize] += 1;
                    }
                }
                let mut direct = vec![0; width + 1];
                for w in 0..1usize << width {
                    if accepts(retained(w, mask, width)) {
                        direct[w.count_ones() as usize] += 1;
                    }
                }
                let mut padded = compact.clone();
                for _ in 0..free {
                    padded = add_free(&padded);
                }
                assert_eq!(padded, direct);
                assert_eq!(
                    direct.iter().sum::<usize>(),
                    compact.iter().sum::<usize>() << free
                );
                for _ in 0..free {
                    let mut inverse = Vec::new();
                    let mut previous = 0;
                    for &count in &padded[..padded.len() - 1] {
                        let term = count.checked_sub(previous).unwrap();
                        inverse.push(term);
                        previous = term;
                    }
                    assert_eq!(Some(&previous), padded.last());
                    padded = inverse;
                }
                assert_eq!(compact, padded);
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 67026);
}

#[test]
fn all_simple_graphs_through_five_vertices() {
    let mut graphs = 0;
    let mut subset_rows = 0;
    for n in 0..=5 {
        let possible: Vec<_> = (0..n)
            .flat_map(|v| (v + 1..n).map(move |w| (v, w)))
            .collect();
        for edge_set in 0..1usize << possible.len() {
            graphs += 1;
            let mut adjacency = vec![false; n * n];
            for (i, &(a, b)) in possible.iter().enumerate() {
                if edge_set & (1 << i) != 0 {
                    adjacency[n * a + b] = true;
                    adjacency[n * b + a] = true;
                }
            }
            let live: Vec<_> = (0..n)
                .filter(|&v| adjacency[n * v..n * (v + 1)].contains(&true))
                .collect();
            let isolates = n - live.len();
            let mut base = vec![0; live.len() + 1];
            for bits in 0..1usize << live.len() {
                let selected = |i: usize| bits & (1 << i) != 0;
                let independent = live.iter().enumerate().all(|(i, &a)| {
                    live.iter()
                        .enumerate()
                        .all(|(j, &b)| !(selected(i) && selected(j) && adjacency[n * a + b]))
                });
                if independent {
                    base[bits.count_ones() as usize] += 1;
                }
            }
            let mut indep = vec![0; n + 1];
            let mut cover = vec![0; n + 1];
            let mut clique = vec![0; n + 1];
            let mut indep_complement = vec![0; n + 1];
            for bits in 0..1usize << n {
                subset_rows += 1;
                let has = |i: usize| bits & (1 << i) != 0;
                let selected_pair = |a: usize, b: usize| has(a) && has(b);
                let weight = bits.count_ones() as usize;
                if possible
                    .iter()
                    .enumerate()
                    .all(|(i, &(a, b))| !selected_pair(a, b) || edge_set & (1 << i) == 0)
                {
                    indep[weight] += 1;
                }
                if possible
                    .iter()
                    .enumerate()
                    .all(|(i, &(a, b))| has(a) || has(b) || edge_set & (1 << i) == 0)
                {
                    cover[weight] += 1;
                }
                if possible
                    .iter()
                    .enumerate()
                    .all(|(i, &(a, b))| !selected_pair(a, b) || edge_set & (1 << i) != 0)
                {
                    clique[weight] += 1;
                }
                if (0..n)
                    .all(|a| (0..n).all(|b| a == b || !selected_pair(a, b) || adjacency[n * a + b]))
                {
                    indep_complement[weight] += 1;
                }
            }
            for _ in 0..isolates {
                base = add_free(&base);
            }
            assert_eq!(base, indep);
            cover.reverse();
            assert_eq!(cover, indep);
            assert_eq!(clique, indep_complement);
        }
    }
    assert_eq!((graphs, subset_rows), (1100, 33867));
}

#[test]
fn same_total_can_hide_different_profiles() {
    let mut positive = vec![0; 4];
    let mut negative = vec![0; 4];
    for x in 0..8usize {
        let counts = if x & 2 == 0 {
            &mut negative
        } else {
            &mut positive
        };
        counts[x.count_ones() as usize] += 1;
    }
    assert_eq!(positive, [0, 1, 2, 1]);
    assert_eq!(negative, [1, 2, 1, 0]);
}

#[test]
fn affine_plane_patch_weights() {
    let mut triples = Vec::new();
    for a in 0..9 {
        for b in a + 1..9 {
            for c in b + 1..9 {
                let collinear =
                    (a % 3 + b % 3 + c % 3) % 3 == 0 && (a / 3 + b / 3 + c / 3) % 3 == 0;
                if collinear && [a, b, c] != [0, 1, 2] && [a, b, c] != [0, 3, 6] {
                    triples.push([a, b, c]);
                }
            }
        }
    }
    assert_eq!(triples.len(), 10);
    let mut survivors = Vec::new();
    for code in 0u32..512 {
        if triples.iter().all(|&[a, b, c]| {
            let bit = |i: usize| (code >> i) & 1;
            bit(a) != bit(b) || bit(b) != bit(c)
        }) {
            survivors.push((code, (code & 7).count_ones(), code.count_ones()));
        }
    }
    assert_eq!(survivors, [(79, 3, 5), (432, 0, 4)]);
}
