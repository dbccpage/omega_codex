const CLAUSES: [[i8; 3]; 5] = [
    [1, 2, -3], [-1, 3, 4], [1, 5, -6], [-2, -5, 7], [-4, 6, -7],
];

fn bit(word: u8, index: u8) -> bool {
    word & (1 << (index - 1)) != 0
}

fn clause_holds(word: u8, clause: &[i8; 3]) -> bool {
    clause.iter().any(|&literal| bit(word, literal.unsigned_abs()) == (literal > 0))
}

fn boundary(word: u8) -> usize {
    [1, 2, 4].into_iter().fold(0, |key, i| (key << 1) | usize::from(bit(word, i)))
}

fn multiplicities(restricted: bool) -> ([u16; 8], [u16; 8]) {
    let mut left = [0; 8];
    let mut right = [0; 8];
    for word in 0..128 {
        let key = boundary(word);
        // The left assignments use x1..x4. Enumerate each exactly once.
        if word < 16 && CLAUSES[..2].iter().all(|c| clause_holds(word, c))
            && (!restricted || bit(word, 3) == bit(word, 1)) {
            left[key] += 1;
        }
        // The right assignments omit x3.
        if !bit(word, 3) && CLAUSES[2..].iter().all(|c| clause_holds(word, c)) {
            right[key] += 1;
        }
    }
    (left, right)
}

fn contract(left: &[u16; 8], right: &[u16; 8]) -> u32 {
    left.iter().zip(right).map(|(&l, &r)| u32::from(l) * u32::from(r)).sum()
}

#[test]
fn every_boundary_count_matches_the_formula() {
    let (left, right) = multiplicities(false);
    assert_eq!(left, [1, 1, 2, 2, 1, 2, 1, 2]);
    assert_eq!(right, [6, 4, 4, 2, 8, 6, 6, 4]);
    for restricted in [false, true] {
        let mut direct = [0_u16; 8];
        for word in 0..128 {
            if CLAUSES.iter().all(|c| clause_holds(word, c))
                && (!restricted || bit(word, 3) == bit(word, 1)) {
                direct[boundary(word)] += 1;
            }
        }
        let (left, right) = multiplicities(restricted);
        for (i, count) in direct.iter().enumerate() {
            assert_eq!(*count, left[i] * right[i]);
        }
        let expected = if restricted { 40 } else { 56 };
        assert_eq!(contract(&left, &right), expected);
    }
}

#[test]
fn support_loses_count_and_pins_recover_entries() {
    let (left, right) = multiplicities(false);
    let (restricted, _) = multiplicities(true);
    let support = left.map(|n| u16::from(n > 0));
    assert_eq!(support, restricted);
    assert_ne!(contract(&left, &right), contract(&restricted, &right));
    for i in 0..8 {
        let mut pin = [0; 8];
        pin[i] = 1;
        assert_eq!(contract(&left, &pin), u32::from(left[i]));
    }
}
