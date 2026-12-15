// --- begin source: omega_engine_v0.0.1__validation__algebra__scalars__validation_polynomial.rs bytes=4656 sha256=72f4b7f4c24484488a668fe780bd435e0dfbc7040cf4be3c37c2a6fc23e2b42c
// Validation: Truncated Polynomial laws â€” scalars/polynomial.rs
//
// Validates boundaries and differential laws for the TruncatedPolynomialAlgebra.

use crate::algebra::scalars::polynomial::{TruncatedPolynomial, TruncatedPolynomialAlgebra};
use crate::algebra::scalars::ring::Ring;
use crate::algebra::higher_product_algebra::HigherProductAlgebra;

// â”€â”€â”€ Violation types â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[derive(Debug, Clone, PartialEq)]
pub enum PolynomialViolation<R: Ring> {
    TruncationExceeded { max: usize, got: usize },
    NonZeroDifferential { got: TruncatedPolynomial<R> },
    NonZeroHigherProduct { got: TruncatedPolynomial<R> },
    DegreeViolation { a: i32, b: i32, got: i32 },
}

// â”€â”€â”€ Validators â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

pub fn validate_polynomial_laws<R: Ring + std::fmt::Debug + PartialEq + Send + Sync>(
    algebra: &TruncatedPolynomialAlgebra<R>,
    witnesses: &[TruncatedPolynomial<R>],
) -> Result<(), PolynomialViolation<R>> {
    witnesses.iter().try_for_each(|a| {
        // P2: Truncation
        if a.coeffs.len() > algebra.truncation {
            return Err(PolynomialViolation::TruncationExceeded {
                max: algebra.truncation,
                got: a.coeffs.len(),
            });
        }

        // P3: m1 = 0
        let dm1 = algebra.m1(a);
        if !algebra.is_zero(&dm1) {
            return Err(PolynomialViolation::NonZeroDifferential { got: dm1 });
        }

        witnesses.iter().try_for_each(|b| {
            // P1: degree bound
            let prod = algebra.m2(a, b);
            if prod.coeffs.len() > algebra.truncation {
                return Err(PolynomialViolation::TruncationExceeded {
                    max: algebra.truncation,
                    got: prod.coeffs.len(),
                });
            }

            witnesses.iter().try_for_each(|c| {
                // P4: m3 = 0
                let hm3 = algebra.m3(a, b, c);
                if !algebra.is_zero(&hm3) {
                    return Err(PolynomialViolation::NonZeroHigherProduct { got: hm3 });
                }
                Ok(())
            })?;
            Ok(())
        })
    })
}

// â”€â”€â”€ Tests â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn truncated_polynomial_bounds_hold() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let witnesses = vec![
            TruncatedPolynomial::monomial(1, 1, 4, 2),
            TruncatedPolynomial::monomial(2, 2, 4, 2),
            algebra.zero(),
        ];
        validate_polynomial_laws(&algebra, &witnesses).expect("polynomial bounds must hold");
    }

    // â”€â”€ Broken mock negative-path tests â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

    #[test]
    fn oversize_polynomial_fails_truncation() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(2, 2);
        // Create a polynomial with more coefficients than the truncation allows
        let oversized = TruncatedPolynomial {
            coeffs: vec![1, 2, 3],  // 3 coeffs, truncation is 2
            truncation: 2,
            differential_degree: 2,
        };
        let res = validate_polynomial_laws(&algebra, &[oversized]);
        assert!(matches!(res, Err(PolynomialViolation::TruncationExceeded { .. })));
    }
}
// --- end source: omega_engine_v0.0.1__validation__algebra__scalars__validation_polynomial.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__validation_polynomial.rs bytes=3847 sha256=a79c6cc034e9248c9aeb82abdb45434cf9d11813ca8b4f747089605f61cd6d27
// Validation: Truncated Polynomial laws — scalars/polynomial.rs
//
// Validates boundaries and differential laws for the TruncatedPolynomialAlgebra.

use crate::obstruction_engine::algebra::scalars::polynomial::{TruncatedPolynomial, TruncatedPolynomialAlgebra};
use crate::obstruction_engine::algebra::scalars::ring::Ring;
use crate::obstruction_engine::algebra::higher_product_algebra::HigherProductAlgebra;

// ─── Violation types ─────────────────────────────────────────

#[derive(Debug, Clone, PartialEq)]
pub enum PolynomialViolation<R: Ring> {
    TruncationExceeded { max: usize, got: usize },
    NonZeroDifferential { got: TruncatedPolynomial<R> },
    NonZeroHigherProduct { got: TruncatedPolynomial<R> },
    DegreeViolation { a: i32, b: i32, got: i32 },
}

// ─── Validators ──────────────────────────────────────────────

pub fn validate_polynomial_laws<R: Ring + std::fmt::Debug + PartialEq>(
    algebra: &TruncatedPolynomialAlgebra<R>,
    witnesses: &[TruncatedPolynomial<R>],
) -> Result<(), PolynomialViolation<R>> {
    witnesses.iter().try_for_each(|a| {
        // P2: Truncation
        if a.coeffs.len() > algebra.truncation {
            return Err(PolynomialViolation::TruncationExceeded {
                max: algebra.truncation,
                got: a.coeffs.len(),
            });
        }

        // P3: m1 = 0
        let dm1 = algebra.m1(a);
        if !algebra.is_zero(&dm1) {
            return Err(PolynomialViolation::NonZeroDifferential { got: dm1 });
        }

        witnesses.iter().try_for_each(|b| {
            // P1: degree bound
            let prod = algebra.m2(a, b);
            if prod.coeffs.len() > algebra.truncation {
                return Err(PolynomialViolation::TruncationExceeded {
                    max: algebra.truncation,
                    got: prod.coeffs.len(),
                });
            }

            witnesses.iter().try_for_each(|c| {
                // P4: m3 = 0
                let hm3 = algebra.m3(a, b, c);
                if !algebra.is_zero(&hm3) {
                    return Err(PolynomialViolation::NonZeroHigherProduct { got: hm3 });
                }
                Ok(())
            })?;
            Ok(())
        })
    })
}

// ─── Tests ───────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn truncated_polynomial_bounds_hold() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let witnesses = vec![
            TruncatedPolynomial::monomial(1, 1, 4, 2),
            TruncatedPolynomial::monomial(2, 2, 4, 2),
            algebra.zero(),
        ];
        validate_polynomial_laws(&algebra, &witnesses).expect("polynomial bounds must hold");
    }

    // ── Broken mock negative-path tests ─────────────────────

    #[test]
    fn oversize_polynomial_fails_truncation() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(2, 2);
        // Create a polynomial with more coefficients than the truncation allows
        let oversized = TruncatedPolynomial {
            coeffs: vec![1, 2, 3],  // 3 coeffs, truncation is 2
            truncation: 2,
            differential_degree: 2,
        };
        let res = validate_polynomial_laws(&algebra, &[oversized]);
        assert!(matches!(res, Err(PolynomialViolation::TruncationExceeded { .. })));
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__validation_polynomial.rs
