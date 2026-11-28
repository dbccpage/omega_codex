#[test]
fn open_twin_quotient_omits_class_sizes() {
    fn observe(parts: [usize; 3]) -> (Vec<u16>, Vec<usize>, Vec<u32>) {
        let labels: Vec<_> = parts.into_iter().enumerate()
            .flat_map(|(label, size)| std::iter::repeat_n(label, size)).collect();
        let rows: Vec<u16> = labels.iter().map(|label| {
            labels.iter().enumerate().filter(|(_, other)| label != *other)
                .fold(0, |row, (i, _)| row | 1 << i)
        }).collect();
        let mut representatives = Vec::new();
        let mut sizes = Vec::new();
        for (i, row) in rows.iter().enumerate() {
            if let Some(class) = representatives.iter().position(|&j: &usize| rows[j] == *row) {
                sizes[class] += 1;
            } else {
                representatives.push(i);
                sizes.push(1);
            }
        }
        let quotient = representatives.iter().map(|&i| {
            representatives.iter().enumerate().filter(|(_, j)| rows[i] & (1 << *j) != 0)
                .fold(0, |mask, (c, _)| mask | 1 << c)
        }).collect();
        let mut degrees: Vec<_> = rows.iter().map(|row| row.count_ones()).collect();
        degrees.sort_unstable();
        (quotient, sizes, degrees)
    }

    let (q, sizes, degrees) = observe([1, 4, 4]);
    let (other_q, other_sizes, other_degrees) = observe([2, 2, 5]);
    assert_eq!(q, [0b110, 0b101, 0b011]);
    assert_eq!(q, other_q);
    assert_eq!(sizes, [1, 4, 4]);
    assert_eq!(other_sizes, [2, 2, 5]);
    assert_eq!(degrees, [5, 5, 5, 5, 5, 5, 5, 5, 8]);
    assert_eq!(other_degrees, [4, 4, 4, 4, 4, 7, 7, 7, 7]);
    assert_eq!(degrees.iter().sum::<u32>(), 48);
    assert_eq!(other_degrees.iter().sum::<u32>(), 48);
}
