#[test]
fn signed_table_and_indicator_answer_the_same_equality_query() {
    for width in 0..=5 {
        let labels = 1_i32 << width;
        for x in 0..labels {
            for y in 0..labels {
                let left = [x, 1];
                let right = [1, -y];
                let separated_sum = left.iter().zip(right).map(|(a, b)| a * b).sum::<i32>();
                let same_bits = (0..width).all(|i| ((x ^ y) >> i) & 1 == 0);
                assert_eq!(separated_sum, x - y);
                assert_eq!(separated_sum == 0, same_bits);
            }
        }
    }
    // Testing the sign would accept just one ordering of the same unequal pair.
    assert!((3_i32 - 5).is_negative());
    assert!((5_i32 - 3).is_positive());
}

#[test]
fn a_nonnegative_mismatch_count_also_decodes_equality_at_zero() {
    for width in 0..=5 {
        let labels = 1_u32 << width;
        for x in 0..labels {
            for y in 0..labels {
                let mut mismatches = 0;
                for i in 0..width {
                    let a = (x >> i) & 1;
                    let b = (y >> i) & 1;
                    mismatches += a * (1 - b) + (1 - a) * b;
                }
                assert_eq!(mismatches, (x ^ y).count_ones());
                assert_eq!(mismatches == 0, x == y);
            }
        }
    }
}

#[test]
fn low_bits_of_the_scaled_count_separate_the_full_closed_count_range() {
    for n in 0..=6 {
        let top = 1_u32 << n;
        for free_bits in 0..=5 {
            for width in 0..=12 {
                let modulus = 1_u32 << width;
                let reports: std::collections::BTreeSet<_> = (0..=top)
                    .map(|count| (count << free_bits) % modulus)
                    .collect();
                assert_eq!(reports.len() == top as usize + 1, free_bits + n < width);
                if width > free_bits + n {
                    for count in 0..=top {
                        assert_eq!(((count << free_bits) % modulus) >> free_bits, count);
                    }
                } else {
                    assert_eq!((top << free_bits) % modulus, 0);
                }
            }
        }
    }
}
