use inquiry_boundary::fiber_minimax::{fiber_minimax, verifies_minimax};
use inquiry_boundary::BigInt;

#[test]
fn odd_width_and_signed_large_midpoints_remain_exact() {
    let base = -(BigInt::from(1) << 150_usize);
    let rows = [("a", &base + 112), ("a", &base + 143), ("b", 4.into())];
    let certificate = fiber_minimax(&rows);
    assert_eq!(certificate.twice_radius, 31.into());
    assert_eq!(certificate.fibers[&"a"].twice_prediction, &base * 2 + 255);
    assert_eq!(certificate.witness, Some((0, 1)));
    assert!(verifies_minimax(&rows, &certificate));
}

#[test]
fn verifier_rejects_missing_or_forged_evidence() {
    let rows = [(0, 1.into()), (0, 4.into()), (1, 8.into())];
    let mut certificate = fiber_minimax(&rows);
    certificate.fibers.remove(&1);
    assert!(!verifies_minimax(&rows, &certificate));

    let mut certificate = fiber_minimax(&rows);
    certificate.witness = Some((0, 2));
    assert!(!verifies_minimax(&rows, &certificate));

    let mut certificate = fiber_minimax(&rows);
    certificate.twice_radius += 1;
    assert!(!verifies_minimax(&rows, &certificate));

    let mut certificate = fiber_minimax(&rows);
    certificate.fibers.get_mut(&0).unwrap().high_row = 0;
    certificate.fibers.get_mut(&0).unwrap().twice_prediction = 2.into();
    assert!(!verifies_minimax(&rows, &certificate));
}

#[test]
fn exhaustive_small_fibers_match_pair_widths() {
    for count in 0..=4 {
        for encoded in 0..6_usize.pow(count) {
            let mut digits = encoded;
            let rows: Vec<_> = (0..count)
                .map(|_| {
                    let digit = digits % 6;
                    digits /= 6;
                    (digit % 2, BigInt::from(digit / 2) - 1)
                })
                .collect();
            let certificate = fiber_minimax(&rows);
            assert!(verifies_minimax(&rows, &certificate));
            let expected = rows
                .iter()
                .flat_map(|(label, low)| {
                    rows.iter()
                        .filter(move |(other, _)| label == other)
                        .map(move |(_, high)| high - low)
                })
                .max()
                .unwrap_or(BigInt::ZERO);
            assert_eq!(expected, certificate.twice_radius);
        }
    }
}
