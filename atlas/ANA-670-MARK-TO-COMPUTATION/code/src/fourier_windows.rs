//! Finite controls for the Fourier support of a truncated arithmetic progression.

#[cfg(test)]
mod tests {
    // Five has order 96 in the multiplicative group modulo 97.
    fn power_mod_97(mut base: u32, mut exponent: usize) -> u32 {
        let mut value = 1;
        while exponent > 0 {
            if exponent % 2 == 1 {
                value = value * base % 97;
            }
            base = base * base % 97;
            exponent /= 2;
        }
        value
    }

    #[test]
    fn direct_dft_on_every_window_in_the_named_fields() {
        for size in [1usize, 2, 3, 4, 6, 8, 12, 16, 24, 32] {
            let root = power_mod_97(5, 96 / size);
            assert_eq!(power_mod_97(root, size), 1);
            assert!((1..size).all(|d| power_mod_97(root, d) != 1));
            for stride in 1..=size {
                for offset in 0..stride {
                    // Read the residue predicate independently at every register position.
                    let occupied: Vec<_> = (0..size).filter(|x| x % stride == offset).collect();
                    for frequency in 0..size {
                        let amplitude = occupied
                            .iter()
                            .fold(0, |sum, x| (sum + power_mod_97(root, frequency * x)) % 97);
                        let harmonic = frequency * stride % size == 0;
                        let closed = frequency * stride * occupied.len() % size == 0;
                        assert_eq!(amplitude == 0, !harmonic && closed);
                        if harmonic {
                            assert_eq!(
                                amplitude,
                                occupied.len() as u32 * power_mod_97(root, frequency * offset) % 97
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn measured_modular_function_fibers_in_a_512_slot_register() {
        let mut powers = Vec::new();
        let mut value = 1;
        for _ in 0..512 {
            powers.push(value);
            value = (2 * value) % 21;
        }
        assert_eq!(&powers[..7], &[1, 2, 4, 8, 16, 11, 1]);
        let image = powers
            .iter()
            .copied()
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(image.len(), 6);
        for (offset, observed) in powers[..6].iter().enumerate() {
            let sources: Vec<_> = powers
                .iter()
                .enumerate()
                .filter_map(|(x, value)| (value == observed).then_some(x))
                .collect();
            assert_eq!(sources.len(), if offset < 2 { 86 } else { 85 });
            let mut zeros = Vec::new();
            for frequency in 0..512 {
                // Integer coefficients in Z[X]/(X^256 + 1), before normalization.
                let mut coefficients = [0i16; 256];
                for x in &sources {
                    let exponent = (frequency * x) % 512;
                    let sign = if exponent < 256 { 1 } else { -1 };
                    coefficients[exponent % 256] += sign;
                }
                if coefficients.iter().all(|c| *c == 0) {
                    zeros.push(frequency);
                }
            }
            if offset < 2 {
                assert_eq!(zeros, [128, 384]);
            } else {
                assert!(zeros.is_empty());
            }
        }
    }

    #[test]
    fn parseval_in_five_residues_permits_nonzero_zero_square_sum() {
        let mut null_vectors = Vec::new();
        for a in 0..5 {
            for b in 0..5 {
                let x = (a + b) % 5;
                let y = (a + 5 - b) % 5;
                let before = (a * a + b * b) % 5;
                let after = (x * x + y * y) % 5;
                assert_eq!(after, 2 * before % 5);
                if before == 0 && (a, b) != (0, 0) {
                    null_vectors.push((a, b));
                }
                if (a, b) == (1, 2) {
                    assert_eq!((x, y, before, after), (3, 4, 0, 0));
                }
            }
        }
        assert_eq!(null_vectors.len(), 8);
        assert!(null_vectors.contains(&(1, 2)));
    }
}
