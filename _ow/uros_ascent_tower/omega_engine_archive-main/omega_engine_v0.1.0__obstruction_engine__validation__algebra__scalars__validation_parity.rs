// Validation: Parity laws — scalars/parity.rs
//
// Validates law witnesses for Parity operators.

use crate::obstruction_engine::algebra::homological::graded_element::Parity;
use crate::obstruction_engine::algebra::scalars::parity::{parity_add, koszul_sign};

// ─── Violation types ─────────────────────────────────────────

#[derive(Debug, Clone, PartialEq)]
pub enum ParityViolation {
    InvolutionFailed { a: Parity, got: Parity },
    SymmetryFailed { a: Parity, b: Parity },
    KoszulSignFailed { a: Parity, b: Parity, got: i8 },
}

// ─── Validators ──────────────────────────────────────────────

pub fn validate_parity_laws(
    witnesses: &[Parity],
) -> Result<(), ParityViolation> {
    witnesses.iter().try_for_each(|&a| {
        if parity_add(a, a) != Parity::Even {
            return Err(ParityViolation::InvolutionFailed { a, got: parity_add(a, a) });
        }

        witnesses.iter().try_for_each(|&b| {
            if koszul_sign(a, b) != koszul_sign(b, a) {
                return Err(ParityViolation::SymmetryFailed { a, b });
            }

            let k = koszul_sign(a, b);
            if a == Parity::Odd && b == Parity::Odd {
                if k != -1 {
                    return Err(ParityViolation::KoszulSignFailed { a, b, got: k });
                }
            } else {
                if k != 1 {
                    return Err(ParityViolation::KoszulSignFailed { a, b, got: k });
                }
            }
            Ok(())
        })
    })
}

// ─── Tests ───────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parity_laws_hold() {
        let witnesses = vec![Parity::Even, Parity::Odd];
        validate_parity_laws(&witnesses).expect("parity operators must satisfy parity algebra laws");
    }

    // Parity uses an enum with only 2 variants — can't mock.
    // Instead verify that the validator is actually exercising all code paths.
    #[test]
    fn parity_laws_single_even() {
        let witnesses = vec![Parity::Even];
        validate_parity_laws(&witnesses).expect("single Even must pass");
    }

    #[test]
    fn parity_laws_single_odd() {
        let witnesses = vec![Parity::Odd];
        validate_parity_laws(&witnesses).expect("single Odd must pass");
    }
}
