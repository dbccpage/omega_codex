//! Finite experiments for Apeiron. No states or cycles are inferred from a
//! sample without specifying a class of predictors.
use std::collections::{BTreeMap, BTreeSet, VecDeque};

const SAMPLE: &[u8] = b"100100";

// Name rows in order of appearance, independent of how reports are spelled.
fn partition(rows: impl IntoIterator<Item = Vec<u8>>) -> Vec<usize> {
    let mut names = BTreeMap::new();
    rows.into_iter()
        .map(|row| {
            let id = names.len();
            *names.entry(row).or_insert(id)
        })
        .collect()
}

fn observed(offsets: &[usize]) -> Vec<usize> {
    partition((0..4).map(|i| offsets.iter().map(|j| SAMPLE[i + j]).collect()))
}

// Every reachable deterministic unary machine first visits 0,1,...,n-1,
// then returns to k. For n <= sample length all those lamps have been read.
fn fits(sample: &[u8], n: usize) -> Vec<(usize, char)> {
    assert!((1..=sample.len()).contains(&n));
    (0..n)
        .filter_map(|k| {
            let at = |i: usize| if i < n { i } else { k + (i - n) % (n - k) };
            sample
                .iter()
                .enumerate()
                .all(|(i, &b)| sample[at(i)] == b)
                .then(|| (k, char::from(sample[at(sample.len())])))
        })
        .collect()
}

type Action = [usize; 3];
const LAMP: [u8; 3] = *b"100";
const A: Action = [1, 2, 0];
const NATIVE: [(char, Action); 2] = [('p', [1, 0, 2]), ('q', [0, 2, 1])];

fn words(bound: usize) -> Vec<(String, Action)> {
    let mut queue = VecDeque::from([(String::new(), [0, 1, 2])]);
    let mut out = Vec::new();
    while let Some((w, f)) = queue.pop_front() {
        if w.len() < bound {
            for (letter, g) in NATIVE {
                queue.push_back((format!("{w}{letter}"), f.map(|x| g[x])));
            }
        }
        out.push((w, f));
    }
    out
}

// First differing time, or a repeated pair certifying agreement forever.
// A probe is applied to a copy after each number of macro repetitions.
fn compare(left: Action, right: Action, probe: Action) -> Result<usize, usize> {
    let mut seen = BTreeSet::new();
    let (mut x, mut y) = (0, 0);
    while seen.insert((x, y)) {
        if LAMP[probe[x]] != LAMP[probe[y]] {
            return Err(seen.len() - 1);
        }
        (x, y) = (left[x], right[y]);
    }
    Ok(seen.len())
}

fn main() {
    for offsets in [&[0][..], &[0, 1], &[0, 1, 2], &[0, 2]] {
        println!("offsets {offsets:?} -> {:?}", observed(offsets));
    }
    for n in 1..=5 {
        println!("n={n}, (return, next bit) {:?}", fits(SAMPLE, n));
    }
    let candidates = words(2);
    let mut matches = Vec::new();
    for (w, f) in candidates {
        match compare(A, f, [0, 1, 2]) {
            Ok(count) => {
                println!("{w}: match, {count} reachable pairs");
                matches.push(f);
            }
            Err(i) => println!("{:?}: first mismatch at {i}", w),
        }
    }
    let [left, right] = matches[..] else {
        panic!("expected two translations")
    };
    for (w, probe) in words(1) {
        if let Err(i) = compare(left, right, probe) {
            println!("probe {w} separates after {i} repetition(s)");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn either_future_column_suffices_with_now() {
        assert_eq!(observed(&[0]), [0, 1, 1, 0]);
        for offsets in [&[0, 1][..], &[0, 2], &[0, 1, 2]] {
            assert_eq!(observed(offsets), [0, 1, 2, 0]);
        }
    }

    #[test]
    fn smallest_dissent_has_five_reachable_records() {
        assert!(fits(SAMPLE, 1).is_empty() && fits(SAMPLE, 2).is_empty());
        assert_eq!(fits(SAMPLE, 3), [(0, '1')]);
        assert_eq!(fits(SAMPLE, 4), [(1, '1')]);
        assert_eq!(fits(SAMPLE, 5), [(1, '0'), (2, '1'), (4, '0')]);
    }

    #[test]
    fn delayed_flash_bound_across_ten_prefixes() {
        for flashes in 1..=10 {
            let sample = b"100".repeat(flashes);
            let first_rival =
                (1..=sample.len()).find(|&n| fits(&sample, n).iter().any(|&(_, bit)| bit == '0'));
            assert_eq!(first_rival, Some(sample.len() - 1));
        }
    }

    #[test]
    fn search_checks_all_seven_words() {
        let trials: Vec<_> = words(2)
            .into_iter()
            .map(|(w, f)| (w, compare(A, f, [0, 1, 2])))
            .collect();
        assert_eq!(
            trials.iter().map(|(w, _)| w.as_str()).collect::<Vec<_>>(),
            ["", "p", "q", "pp", "pq", "qp", "qq"]
        );
        assert_eq!(
            trials.into_iter().map(|(_, r)| r).collect::<Vec<_>>(),
            [Err(1), Err(2), Err(1), Err(1), Ok(3), Ok(3), Err(1)]
        );
    }

    #[test]
    fn probe_separates_translations_that_match_forever() {
        let w = words(2);
        let (pq, qp) = (w[4].1, w[5].1);
        assert_eq!(compare(pq, qp, [0, 1, 2]), Ok(3));
        assert_eq!(compare(pq, qp, NATIVE[0].1), Err(1));
        assert_eq!(compare(pq, qp, NATIVE[1].1), Ok(3));
    }
}
