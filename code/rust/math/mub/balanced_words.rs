//! Balanced length-six words used in the two-circulant calculations.

use engine_combinatorics::enumeration::next_permutation;

pub type GammaVec = [i64; 6];

fn balanced_words(charges: [i64; 2]) -> Vec<GammaVec> {
    let mut indices = [0, 0, 0, 1, 1, 1];
    let mut words = Vec::with_capacity(20);
    loop {
        words.push(indices.map(|i| charges[i]));
        if !next_permutation(&mut indices) {
            return words;
        }
    }
}

/// The distinct permutations of three negative and three positive unit charges, in order.
pub fn gamma1_permutations() -> Vec<GammaVec> {
    balanced_words([-1, 1])
}

/// The distinct permutations of three negative and three positive triple charges, in order.
pub fn gamma2_permutations() -> Vec<GammaVec> {
    balanced_words([-3, 3])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn charge_words_retain_lexicographic_order() {
        for (charge, actual) in [(1, gamma1_permutations()), (3, gamma2_permutations())] {
            let expected: Vec<GammaVec> = (0u8..64)
                .filter(|mask| mask.count_ones() == 3)
                .map(|mask| {
                    std::array::from_fn(|i| {
                        if mask & (1 << (5 - i)) == 0 {
                            -charge
                        } else {
                            charge
                        }
                    })
                })
                .collect();
            assert_eq!(actual, expected);
        }
    }
}
