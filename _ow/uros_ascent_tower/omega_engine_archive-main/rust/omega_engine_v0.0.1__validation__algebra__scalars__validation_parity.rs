// Validation: Parity laws â€” scalars/parity.rs
//
// Validates law witnesses for Parity operators.

use crate::algebra::scalars::parity::{koszul_sign, parity_add};
use crate::types::Parity;

// â”€â”€â”€ Violation types â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[derive(Debug, Clone, PartialEq)]
pub enum ParityViolation {
    InvolutionFailed { a: Parity, got: Parity },
    SymmetryFailed { a: Parity, b: Parity },
    KoszulSignFailed { a: Parity, b: Parity, got: i8 },
}

// â”€â”€â”€ Validators â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

pub fn validate_parity_laws(witnesses: &[Parity]) -> Result<(), ParityViolation> {
    witnesses.iter().try_for_each(|&a| {
        if parity_add(a, a) != Parity::Even {
            return Err(ParityViolation::InvolutionFailed {
                a,
                got: parity_add(a, a),
            });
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

// â”€â”€â”€ Tests â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parity_laws_hold() {
        let witnesses = vec![Parity::Even, Parity::Odd];
        validate_parity_laws(&witnesses)
            .expect("parity operators must satisfy parity algebra laws");
    }

    // Parity uses an enum with only 2 variants â€” can't mock.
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
