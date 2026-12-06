//! Exhaustive conditional checks for the hidden last unit in Lemma 5.3.

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    fn gcd(mut a: u32, mut b: u32) -> u32 {
        while b != 0 {
            (a, b) = (b, a % b);
        }
        a
    }

    fn split(product: u32, public_root: u32, modulus: u32) -> bool {
        let divisor = gcd(product.abs_diff(public_root), modulus);
        1 < divisor && divisor < modulus
    }

    #[test]
    fn conditional_counts_for_every_public_square_multiplier_and_root() {
        for (modulus, kernel_size) in [(9, 2usize), (15, 4), (21, 4), (45, 4), (105, 8)] {
            let units: Vec<_> = (1..modulus).filter(|z| gcd(*z, modulus) == 1).collect();
            let mut by_square = BTreeMap::<u32, Vec<u32>>::new();
            for &z in &units {
                by_square.entry(z * z % modulus).or_default().push(z);
            }
            for (square, roots) in &by_square {
                assert_eq!(roots.len(), kernel_size);
                for &a in &units {
                    let public_product_square = a * a % modulus * square % modulus;
                    for &y in &by_square[&public_product_square] {
                        let splits = roots
                            .iter()
                            .filter(|z| split(a * **z % modulus, y, modulus))
                            .count();
                        assert_eq!(
                            splits,
                            kernel_size - 2,
                            "N={modulus}, a={a}, w={square}, y={y}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn leaking_the_hidden_root_can_remove_every_split() {
        for modulus in [15, 21, 45, 105] {
            for z in (1..modulus).filter(|z| gcd(*z, modulus) == 1) {
                for a in (1..modulus).filter(|a| gcd(*a, modulus) == 1) {
                    let y = a * z % modulus;
                    assert_eq!(
                        y * y % modulus,
                        (a * a % modulus) * (z * z % modulus) % modulus
                    );
                    assert!(!split(a * z % modulus, y, modulus));
                }
            }
        }
    }
}
