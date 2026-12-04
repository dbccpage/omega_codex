// Independent finite controls for deterministic recognition on Boolean streams.
fn word(value: usize, length: usize) -> Vec<bool> {
    (0..length).rev().map(|i| (value >> i) & 1 == 1).collect()
}

fn push(state: usize, bit: bool, width: usize) -> usize {
    ((state << 1) | usize::from(bit)) & ((1 << width) - 1)
}

fn report(bits: &[bool], width: usize) -> bool {
    bits.len().checked_sub(width).is_some_and(|i| bits[i])
}

#[test]
fn windows_agree_with_direct_indexing() {
    for length in 0..=12 {
        for value in 0..1 << length {
            let bits = word(value, length);
            for width in 1..=8 {
                let state = bits.iter().fold(0, |s, &b| push(s, b, width));
                assert_eq!(state >> (width - 1) == 1, report(&bits, width));
            }
        }
    }
}

#[test]
fn zero_continuations_distinguish_every_full_window() {
    for width in 1..=8 {
        let mut profiles = std::collections::BTreeSet::new();
        for value in 0..1 << width {
            let mut bits = word(value, width);
            let mut answers = Vec::new();
            for _ in 0..width {
                answers.push(report(&bits, width));
                bits.push(false);
            }
            assert!(profiles.insert(answers));
        }
        assert_eq!(profiles.len(), 1 << width);
    }
    assert!(!report(&[false, true, false], 3));
    assert!(!report(&[false, false, false], 3));
    assert!(report(&[false, true, false, false], 3));
    assert!(!report(&[false, false, false, false], 3));
}

#[test]
fn nonzero_readout_requires_a_fitting_unsigned_count() {
    for width in 1..=10 {
        for count in 0..1 << width {
            let bits = word(count, width);
            assert_eq!(bits.iter().any(|&b| b), count != 0);
        }
        assert_eq!(word(1 << width, width), word(0, width));
    }
    assert!(!word(0, 0).iter().any(|&b| b));
}

#[test]
fn existence_discards_duplicate_leaf_multiplicity() {
    let satisfying = |assignment: bool| assignment;
    let source = [false, true].into_iter().filter(|&a| satisfying(a)).count();
    let twice = [satisfying, satisfying];
    let witnesses: Vec<_> = [false, true].into_iter()
        .map(|a| twice.iter().filter(|leaf| leaf(a)).count()).collect();
    assert_eq!(source, 1);
    assert_eq!(witnesses, [0, 2]);
    assert_eq!(source > 0, witnesses.iter().any(|&n| n > 0));
    assert_ne!(source, witnesses.iter().sum::<usize>());
}
