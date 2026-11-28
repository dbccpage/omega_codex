use std::collections::BTreeMap;

fn permutations(xs: &mut [usize], i: usize, out: &mut Vec<Vec<usize>>) {
    if i == xs.len() {
        out.push(xs.to_vec());
        return;
    }
    for j in i..xs.len() {
        xs.swap(i, j);
        permutations(xs, i + 1, out);
        xs.swap(i, j);
    }
}

#[test]
fn exact_images_partition_permutations_by_unseen_factorial() {
    for n in 0..=7 {
        let mut labels: Vec<_> = (0..n).collect();
        let mut maps = Vec::new();
        permutations(&mut labels, 0, &mut maps);
        for mask in 0..(1_usize << n) {
            let mut fibers = BTreeMap::new();
            for p in &maps {
                let observed: Vec<_> = (0..n)
                    .filter(|i| mask >> i & 1 == 1)
                    .map(|i| p[i])
                    .collect();
                *fibers.entry(observed).or_insert(0_usize) += 1;
            }
            let unseen = n - mask.count_ones() as usize;
            let completions: usize = (1..=unseen).product();
            assert!(fibers.values().all(|&size| size == completions));
            assert_eq!(fibers.len() * completions, maps.len());
            assert_eq!(completions == 1, unseen <= 1);
        }
    }
}

#[test]
fn coarsening_collapses_maps_even_with_every_point_queried() {
    // The zero-test on the readout fixes 0 and returns the same answer at 1, 2 and 3.
    let identity = [0, 1, 2, 3];
    let mut maps = Vec::new();
    permutations(&mut identity.clone(), 0, &mut maps);
    let compatible: Vec<_> = maps
        .iter()
        .filter(|p| identity.iter().all(|&i| (p[i] == 0) == (i == 0)))
        .collect();
    assert_eq!(compatible.len(), 6);
    assert!(compatible.iter().any(|p| p[1] != identity[1]));
}

// Replay only the source's inner rule 12 -> 21. Offsets refer to the current word.
fn replay(start: &[u8], offsets: &[usize]) -> Option<Vec<u8>> {
    let mut word = start.to_vec();
    for &i in offsets {
        if word.get(i..)?.get(..2)? != [1, 2] {
            return None;
        }
        word.swap(i, i + 1);
    }
    Some(word)
}

#[test]
fn disjoint_occurrences_keep_offsets_and_a_reused_offset_fails() {
    fn contexts() -> Vec<Vec<u8>> {
        (0..=3)
            .flat_map(|n| {
                (0..1_usize << n)
                    .map(move |bits| (0..n).map(|i| 1 + ((bits >> i) & 1) as u8).collect())
            })
            .collect()
    }
    let contexts = contexts();
    for before in &contexts {
        for gap in &contexts {
            for after in &contexts {
                let with = |site: &[u8]| {
                    [
                        before.as_slice(),
                        site,
                        gap.as_slice(),
                        site,
                        after.as_slice(),
                    ]
                    .concat()
                };
                let source = with(&[1, 2]);
                let target = with(&[2, 1]);
                let a = before.len();
                let b = a + 2 + gap.len();
                assert_eq!(replay(&source, &[a, b]).as_ref(), Some(&target));
                assert_eq!(replay(&source, &[b, a]).as_ref(), Some(&target));
                assert_eq!(replay(&source, &[a, a]), None);
            }
        }
    }
}
