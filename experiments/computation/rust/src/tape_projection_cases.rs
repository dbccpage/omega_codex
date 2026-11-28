use crate::projection;

#[test]
fn unpaired_bit_halts_with_empty_loose_output() {
    let input = [true];
    let (terminal, count) = projection::clock(4, &projection::initial(&input)).unwrap();
    assert_eq!(count, 3);
    assert!(projection::output(&terminal).is_empty());
    assert!(projection::clock(count - 1, &projection::initial(&input)).is_none());
}

#[test]
fn decoding_a_pair_does_not_certify_canonical_input() {
    let canonical = projection::tpair(&[], &[]).unwrap();
    let other = [false, true];
    assert_ne!(canonical, other);
    assert_eq!(projection::dec(&canonical), projection::dec(&other));
    let (x, y) = projection::dec(&other);
    assert_eq!(projection::tpair(&x, &y).unwrap(), canonical);
}
