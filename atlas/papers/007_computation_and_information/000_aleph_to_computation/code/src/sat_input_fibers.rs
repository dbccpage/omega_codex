use std::collections::BTreeMap;

type Literal = (usize, bool);
type Formula = Vec<Vec<Literal>>;

fn slot_width(n: usize) -> usize {
    ((2 * n).checked_ilog2().unwrap_or(0) + 1) as usize
}

fn decode(bits: &[bool]) -> (usize, Formula) {
    let n = bits.iter().take_while(|&&x| x).count();
    let body = bits.get(n + 1..).unwrap_or_default();
    let width = slot_width(n);
    let clauses = body.chunks_exact(3 * width).map(|clause| {
        clause.chunks_exact(width).filter_map(|slot| {
            let value = slot.iter().rev().fold(0, |acc, &bit| 2 * acc + usize::from(bit));
            value.checked_sub(1).map(|v| (v / 2, v % 2 == 1))
        }).collect()
    }).collect();
    (n, clauses)
}

fn prefix_spellings(formula: &Formula) -> usize {
    formula.iter().map(|c| [1, 3, 3, 1][c.len()]).product()
}

fn predicted_through(n: usize, formula: &Formula, limit: usize) -> usize {
    let block = 3 * slot_width(n);
    let needed = n + 1 + block * formula.len();
    let without_delimiter = usize::from(formula.is_empty() && n <= limit);
    if needed > limit {
        return without_delimiter;
    }
    let tail_lengths = block.min(limit - needed + 1);
    without_delimiter + prefix_spellings(formula) * ((1 << tail_lengths) - 1)
}

#[test]
fn all_decoded_fibers_through_sixteen_bits() {
    const LIMIT: usize = 16;
    let mut groups = BTreeMap::new();
    for len in 0..=LIMIT {
        for number in 0..(1usize << len) {
            let bits: Vec<_> = (0..len).map(|j| (number >> j) & 1 == 1).collect();
            *groups.entry(decode(&bits)).or_insert(0usize) += 1;
        }
    }
    assert_eq!(groups.values().sum::<usize>(), (1 << (LIMIT + 1)) - 1);
    for ((n, formula), count) in groups {
        assert_eq!(count, predicted_through(n, &formula, LIMIT), "{n}, {formula:?}");
    }
}

fn word(bits: &str) -> Vec<bool> {
    bits.bytes().map(|b| match b {
        b'0' => false,
        b'1' => true,
        _ => panic!("binary digit expected"),
    }).collect()
}

#[test]
fn full_one_clause_fibers_and_raw_exceptions() {
    let singleton = vec![vec![(0, true)]];
    let mut multiplicities = BTreeMap::new();
    // All possible raw inputs at n=1 with zero or one clause; include the
    // separate missing-delimiter input. Two complete clauses need 12 body bits.
    *multiplicities.entry(decode(&[true])).or_insert(0) += 1;
    for len in 0..12 {
        for number in 0..(1usize << len) {
            let mut bits = vec![true, false];
            bits.extend((0..len).map(|j| number & (1 << j) != 0));
            *multiplicities.entry(decode(&bits)).or_insert(0) += 1;
        }
    }
    assert_eq!(multiplicities[&(1, singleton.clone())], 189);
    assert_eq!(multiplicities[&(1, vec![])], 64);
    assert_eq!(multiplicities[&(1, vec![vec![]])], 63);
    assert_eq!(decode(&word("10010000")), (1, singleton.clone()));
    assert_eq!(decode(&word("100001001")), (1, singleton));
    assert_eq!(decode(&word("10110000")), (1, vec![vec![(1, false)]]));
}
