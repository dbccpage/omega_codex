use std::collections::HashSet;

// Each slot can be absent or contain exactly width bits, including an all-zero unit.
fn units(bits: &[bool], width: usize, slots: usize) -> Vec<Option<Vec<bool>>> {
    assert!(width > 0);
    (0..slots).map(|slot| {
        let start = slot * width;
        if start > bits.len() {
            return None;
        }
        Some((start..start + width).map(|i| {
            bits.get(i).copied().unwrap_or(i == bits.len())
        }).collect())
    }).collect()
}

fn decode_complete(record: &[Option<Vec<bool>>]) -> Vec<bool> {
    let mut bits: Vec<_> = record.iter().flatten().flatten().copied().collect();
    let marker = bits.iter().rposition(|&b| b).expect("complete record contains its marker");
    bits.truncate(marker);
    bits
}

#[test]
fn exact_unit_budget_for_all_words_through_eight_bits() {
    for max_len in 0..=8 {
        let words: Vec<Vec<bool>> = (0..=max_len).flat_map(|len| {
            (0..(1usize << len)).map(move |pattern| {
                (0..len).map(|i| (pattern >> i) & 1 == 1).collect()
            })
        }).collect();
        for width in 1..=4 {
            for slots in 0..=max_len / width + 2 {
                let mut seen = HashSet::new();
                for word in &words {
                    let record = units(word, width, slots);
                    if max_len < width * slots {
                        assert_eq!(decode_complete(&record), *word);
                    }
                    seen.insert(record);
                }
                assert_eq!(seen.len() == words.len(), max_len == 0 || max_len < width * slots);
            }
        }
    }
}

#[test]
fn final_data_bit_can_look_like_the_marker() {
    let short = [false, false, false];
    let long = [false, false, false, true];
    assert_eq!(units(&short, 2, 2), units(&long, 2, 2));
    assert_eq!(units(&short, 2, 3)[2], None);
    assert_eq!(units(&long, 2, 3)[2], Some(vec![true, false]));
}

#[test]
fn sum_over_a_shared_index_preserves_the_equality_constraint() {
    for a in -1..=1 {
        for b in -1..=1 {
            for c in -1..=1 {
                for d in -1..=1 {
                    let left = [a, b];
                    let right = [c, d];
                    let mut joined = 0;
                    for i in 0..2 {
                        for j in 0..2 {
                            if i == j { joined += left[i] * right[j]; }
                        }
                    }
                    assert_eq!(joined, a * c + b * d);
                }
            }
        }
    }
    let left = [1i32, 0];
    let right = [0i32, 1];
    assert_eq!(left[0] * right[0] + left[1] * right[1], 0);
    assert_eq!(left.iter().sum::<i32>() * right.iter().sum::<i32>(), 1);
}
