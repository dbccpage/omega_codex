// --- begin source: omega_engine_v0.0.1__validation__algebra__scalars__validation_parity.rs bytes=3397 sha256=e2cf1622d88cc4ebce1e5051317e354fbf39a00d70b648d93719b325ecc69b60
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
// --- end source: omega_engine_v0.0.1__validation__algebra__scalars__validation_parity.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__validation_parity.rs bytes=2670 sha256=e59f6fbe21f2195650ba9afc7bae0d8649667743367b36f44e21cde1b4cb5fba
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__validation_parity.rs
