use std::collections::HashSet;

// Build the directed chain explicitly so the observed tags and incident edges
// come from the generated state, including requests beyond its final vertex.
fn chain_labels(n: usize) -> Vec<[bool; 3]> {
    let mut labels = vec![[false; 3]; n + 1];
    for head in 1..=n {
        labels[head][0] = true;
        labels[head][1] = true;
        labels[head - 1][2] = true;
    }
    labels
}

#[test]
fn compare_both_chain_observations() {
    for n in 0..=24 {
        let labels = chain_labels(n);
        for d in 0..=30 {
            let mut windows = HashSet::new();
            let mut endpoints = HashSet::new();
            for i in 0..=n {
                let start = i.saturating_sub(d);
                let report: Vec<_> = (start..=start + 2 * d)
                    .map(|k| labels.get(k).copied().unwrap_or([false; 3]))
                    .collect();
                windows.insert(report);
                let left = (i <= d).then_some(i);
                let right = (n - i <= d).then_some(n - i);
                endpoints.insert((left, right));
            }
            assert_eq!(windows.len() == n + 1, n == 0 || (d == 0 && n <= 2));
            assert_eq!(endpoints.len() == n + 1, n <= 2 * d + 2);
        }
    }
}

fn decode_two(bits: &[bool]) -> Vec<usize> {
    let mut result = Vec::new();
    for block in bits.chunks(2) {
        match block {
            [low, false] => result.push(usize::from(*low)),
            _ => break,
        }
    }
    result
}

#[test]
fn decoder_keeps_prefix_at_first_invalid_block() {
    for len in 0..=10 {
        for value in 0..(1usize << len) {
            let bits: Vec<_> = (0..len).map(|j| value & (1 << j) != 0).collect();
            let decoded = decode_two(&bits);
            let prefix: Vec<_> = decoded.iter().flat_map(|&i| [i == 1, false]).collect();
            assert_eq!(prefix, bits[..prefix.len()]);
            let tail = &bits[prefix.len()..];
            assert!(tail.len() < 2 || tail[1]);
            assert_eq!(decode_two(&prefix), decoded);
        }
    }
    assert_eq!(decode_two(&[false, false, false, true]), vec![0]);
    assert_eq!(decode_two(&[false, false]), vec![0]);
}
