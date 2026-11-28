type Marks = (u8, u8);

#[test]
fn matching_labels_for_two_weight_one_components() {
    let words: Vec<u8> = (0u8..32).filter(|w| w.count_ones() == 1).collect();
    assert_eq!(words.len(), 5);
    let rank = |word| words.iter().position(|&w| w == word).unwrap() as u8;
    let settings: Vec<Marks> = words
        .iter()
        .flat_map(|&a| words.iter().map(move |&b| (a, b)))
        .collect();
    let split = |(a, b)| (rank(a) << 3) | rank(b);
    let packed = |(a, b)| 5 * rank(a) + rank(b);
    let narrow = |(a, b)| ((rank(a) % 4) << 2) | (rank(b) % 4);
    let mut false_truncations = 0;
    let mut false_narrow_fields = 0;
    for &left in &settings {
        assert!(split(left) < 64 && packed(left) < 32);
        for &right in &settings {
            let same_marks = left == right;
            assert_eq!(split(left) == split(right), same_marks);
            assert_eq!(packed(left) == packed(right), same_marks);
            if !same_marks {
                false_truncations += usize::from(split(left) % 32 == split(right) % 32);
                false_narrow_fields += usize::from(narrow(left) == narrow(right));
            }
        }
    }
    assert_eq!(settings.len().pow(2), 625);
    assert_eq!((false_truncations, false_narrow_fields), (10, 24));
}
