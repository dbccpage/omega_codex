fn degree(poly: u16) -> u32 {
    u16::BITS - 1 - poly.leading_zeros()
}

fn remainder(mut poly: u16, divisor: u16) -> u16 {
    let divisor_degree = degree(divisor);
    while poly != 0 && degree(poly) >= divisor_degree {
        poly ^= divisor << (degree(poly) - divisor_degree);
    }
    poly
}

fn carryless_product(mut a: u16, mut b: u16) -> u16 {
    let mut product = 0;
    while b != 0 {
        if b & 1 != 0 {
            product ^= a;
        }
        a <<= 1;
        b >>= 1;
    }
    product
}

// Consume one coefficient at a time, reducing each shift immediately.
fn multiply_words(a: u16, b: u16, modulus: u16, width: u32) -> u16 {
    let top = 1 << width;
    let mut value = 0;
    for slot in (0..width).rev() {
        value <<= 1;
        if value & top != 0 {
            value ^= modulus;
        }
        if b & (1 << slot) != 0 {
            value ^= a;
        }
    }
    value
}

#[test]
fn inverse_search_matches_proper_factor_search() {
    let expected = [2, 1, 2, 3, 6, 9];
    for (index, expected_count) in expected.into_iter().enumerate() {
        let width = index as u32 + 1;
        let size = 1u16 << width;
        let mut passing = 0;
        for modulus in size..2 * size {
            let mut all_units = true;
            for a in 0..size {
                let mut has_inverse = false;
                for b in 0..size {
                    let value = multiply_words(a, b, modulus, width);
                    assert_eq!(value, remainder(carryless_product(a, b), modulus));
                    has_inverse |= value == 1;
                }
                all_units &= a == 0 || has_inverse;
            }
            // A reducible degree-s polynomial has a factor of degree at most s/2.
            let limit = 1u16 << (width / 2 + 1);
            let has_factor = (2..limit).any(|f| remainder(modulus, f) == 0);
            assert_eq!(all_units, !has_factor);
            passing += u32::from(all_units);
        }
        assert_eq!(passing, expected_count);
    }
}

#[test]
fn the_same_two_bits_have_different_squares() {
    let x = 0b10;
    assert_eq!(multiply_words(x, x, 0b100, 2), 0);
    assert_eq!(multiply_words(x, x, 0b111, 2), 0b11);
    assert_eq!(multiply_words(x, 0b11, 0b111, 2), 1);
}

#[test]
fn two_point_reports_depend_on_the_modulus() {
    for (modulus, occupied, multiplicity) in [(0b100, 8, 2), (0b111, 16, 1)] {
        let mut counts = [0; 16];
        for slope in 0..4 {
            for offset in 0..4 {
                let second = multiply_words(slope, 0b10, modulus, 2) ^ offset;
                counts[usize::from(4 * offset + second)] += 1;
            }
        }
        assert_eq!(counts.iter().filter(|&&n| n != 0).count(), occupied);
        assert!(counts.iter().all(|&n| n == 0 || n == multiplicity));
    }
}
