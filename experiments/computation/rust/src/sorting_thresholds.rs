type Gate = (usize, usize);

fn run(mut word: [u8; 4], network: &[Gate]) -> [u8; 4] {
    for &(left, right) in network {
        if word[left] > word[right] {
            word.swap(left, right);
        }
    }
    word
}

fn binary_word(index: usize) -> [u8; 4] {
    std::array::from_fn(|wire| ((index >> wire) & 1) as u8)
}

#[test]
fn fixed_threshold_families() {
    for q in 0usize..=8 {
        let thresholds = q.saturating_sub(1);
        for mask in 0..1usize << thresholds {
            let reported = |a, b| (1..q).all(|h| {
                mask & (1 << (h - 1)) == 0 || a < h || h <= b
            });
            let exact = (0..q).all(|a| (0..q).all(|b| reported(a, b) == (a <= b)));
            assert_eq!(exact, mask == (1 << thresholds) - 1);
            for k in 1..q {
                assert_eq!(reported(k, k - 1), mask & (1 << (k - 1)) == 0);
            }
        }
    }
}

#[test]
fn false_scratch_can_hide_a_failure() {
    let net = [(0, 3), (0, 1), (1, 2)];
    let mut failures = Vec::new();
    for index in 0..16 {
        let word = binary_word(index);
        let result = run(word, &net);
        if !result[..3].is_sorted() {
            failures.push((word, result));
        }
    }
    assert_eq!(failures, [([1, 1, 0, 1], [1, 0, 1, 1])]);
}

fn count_sorters(net: &mut Vec<Gate>, depth: usize) -> usize {
    if depth == 0 {
        return usize::from((0..16).all(|i| run(binary_word(i), net).is_sorted()));
    }
    let mut count = 0;
    for left in 0..4 {
        for right in left + 1..4 {
            net.push((left, right));
            count += count_sorters(net, depth - 1);
            net.pop();
        }
    }
    count
}

#[test]
fn minimum_four_wire_length() {
    let counts: Vec<_> = (0..=5).map(|d| count_sorters(&mut Vec::new(), d)).collect();
    assert_eq!(counts, [0, 0, 0, 0, 0, 12]);
    let opt4 = [(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)];
    for i in 0..256usize {
        let word = std::array::from_fn(|j| ((i >> (2 * j)) & 3) as u8);
        let sorted = run(word, &opt4);
        assert!(sorted.is_sorted());
        for h in 1..4 {
            let cut = |v: u8| u8::from(v >= h);
            assert_eq!(sorted.map(cut), run(word.map(cut), &opt4));
        }
    }
}
