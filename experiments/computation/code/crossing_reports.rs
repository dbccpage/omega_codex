// Finite checks for the definitions in EightSquareStatement.lean, credited in the review.
fn sign(p: u8, q: u8, with_cubic_terms: bool) -> i32 {
    let [a, b, c] = [p & 1, (p >> 1) & 1, (p >> 2) & 1];
    let [d, e, f] = [q & 1, (q >> 1) & 1, (q >> 2) & 1];
    let quadratic = a * (d + e + f) + b * (e + f) + c * f;
    let cubic = d * b * c + a * e * c + a * b * f;
    if (quadratic + if with_cubic_terms { cubic } else { 0 }) % 2 == 0 { 1 } else { -1 }
}

fn contribution(k: u8, p: u8, q: u8) -> i32 {
    if (p ^ q) == k { sign(p, q, true) } else { 0 }
}

#[test]
fn eight_square_cancellation_and_crossing() {
    let mut sign_cases = 0;

    let mut quadratic_failures = 0;
    for x in 0..8 {
        for y in 0..8 {
            for u in 0..8 {
                for v in 0..8 {
                    let row: i32 = (0..8).map(|k| contribution(k, x, y) * contribution(k, v, u)).sum();
                    let col: i32 = (0..8).map(|k| contribution(k, x, u) * contribution(k, v, y)).sum();
                    assert_eq!(row + col, 2 * i32::from(x == v && y == u));
                    if (x ^ y) == (v ^ u) && y != u {
                        sign_cases += 1;
                        assert_eq!(row, -col);
                        assert_eq!(row.abs(), 1);
                        if sign(x, y, false) * sign(v, u, false)
                            + sign(x, u, false) * sign(v, y, false) != 0 {
                            quadratic_failures += 1;
                        }
                    }
                }
            }
        }
    }
    assert_eq!(sign_cases, 448);
    assert!(quadratic_failures > 0);
}

#[test]
fn independent_one_bit_messages_cannot_test_pair_equality() {
    // Each four-bit table specifies every possible binary message on a pair of bits.
    for left in 0u8..16 {
        for right in 0u8..16 {
            let mut observed = [[None; 2]; 2];
            let mut conflict = false;
            for a in 0..4 {
                for b in 0..4 {
                    let cell = &mut observed[((left >> a) & 1) as usize][((right >> b) & 1) as usize];
                    if let Some(previous) = cell {
                        conflict |= *previous != (a == b);
                    }
                    *cell = Some(a == b);
                }
            }
            assert!(conflict);
        }
    }
}

/// Minimum depth among all public binary protocols for equality on this rectangle.
/// A party's next bit partitions the remaining rows or the remaining columns.
fn public_depth(rows: u8, columns: u8, cache: &mut std::collections::HashMap<(u8, u8), u8>) -> u8 {
    if rows & columns == 0 || (rows == columns && rows.count_ones() == 1) {
        return 0;
    }
    if let Some(&depth) = cache.get(&(rows, columns)) {
        return depth;
    }
    let mut best = u8::MAX;
    for split_rows in [true, false] {
        let side = if split_rows { rows } else { columns };
        let mut part = side.wrapping_sub(1) & side;
        while part != 0 {
            let other = side ^ part;
            if part < other {
                let branches = if split_rows {
                    [(part, columns), (other, columns)]
                } else {
                    [(rows, part), (rows, other)]
                };
                let depth = branches.into_iter().map(|(r, c)| public_depth(r, c, cache)).max().unwrap();
                best = best.min(1 + depth);
            }
            part = part.wrapping_sub(1) & side;
        }
    }
    assert_ne!(best, u8::MAX);
    cache.insert((rows, columns), best);
    best
}

#[test]
fn interactive_equality_on_four_pairs_costs_three_public_bits() {
    let mut cache = std::collections::HashMap::new();
    for (alphabet, expected) in [(1, 0), (3, 2), (15, 3), (255, 4)] {
        assert_eq!(public_depth(alphabet, alphabet, &mut cache), expected);
    }
}
