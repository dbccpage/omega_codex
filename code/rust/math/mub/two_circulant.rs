//! Symbolic Fourier-character check for Jaswal, Proposition 9.12(b).
//! A monomial is its six signed Laurent exponents in the independent
//! phases of the first rows of A and B. No phase sampling is involved.

use crate::native::exact::mub6_matolcsi_weiner_conj2::gamma1_permutations;
use std::collections::BTreeMap;

fn exponents(charge: &[i64; 6], column: usize, transpose: bool) -> [i64; 6] {
    let mut powers = [0; 6];
    for (row, &power) in charge.iter().enumerate() {
        let (i, j) = if transpose {
            (column, row)
        } else {
            (row, column)
        };
        let b_block = (i < 3) != (j < 3);
        let offset = if i < 3 { j + 6 - i } else { i + 6 - j };
        let symbol = 3 * usize::from(b_block) + offset % 3;
        powers[symbol] += if i < 3 { power } else { -power };
    }
    powers
}

fn cancels(charge: &[i64; 6], transpose: bool, lower_right_minus: bool) -> bool {
    let mut coefficients = BTreeMap::new();
    for column in 0..6 {
        let negative = lower_right_minus && column >= 3 && charge[3..].iter().sum::<i64>() % 2 != 0;
        *coefficients
            .entry(exponents(charge, column, transpose))
            .or_insert(0) += if negative { -1 } else { 1 };
    }
    coefficients.values().all(|&c| c == 0)
}

/// Recompute both charge orbits, on M and its transpose, for indeterminate unit phases.
pub fn verify_two_circulant_characters() -> Result<usize, &'static str> {
    let mut verified = 0;
    for balanced in gamma1_permutations() {
        for multiplier in [1, 3] {
            let charge = balanced.map(|v| multiplier * v);
            for transpose in [false, true] {
                if !cancels(&charge, transpose, true) {
                    return Err("uncancelled two-circulant Laurent coefficient");
                }
                verified += 1;
            }
        }
    }
    Ok(verified)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_charges_cancel_only_with_the_correct_sign() {
        assert_eq!(verify_two_circulant_characters(), Ok(80));
        let charge = [1, 1, 1, -1, -1, -1];
        assert!(!cancels(&charge, false, false));
        assert!(!cancels(&charge.map(|x| 2 * x), false, true));
    }
}
