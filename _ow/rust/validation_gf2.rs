// --- begin source: omega_engine_v0.0.1__validation__algebra__scalars__validation_gf2.rs bytes=5872 sha256=e29a0559e1fe0123d58a99d06c9137cdd7ab71f480f17c6dbc34c60cd0b1f721
// Validation: GF(2) Field laws â€” scalars/gf2_arithmetic.rs.

use crate::algebra::scalars::gf2_arithmetic::{CharacteristicTwo, Gf2};
use crate::algebra::scalars::ring::{Field, Ring, Semiring};

// â”€â”€â”€ Violation types â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[derive(Debug, Clone, PartialEq)]
pub enum Gf2Violation<R: std::fmt::Debug> {
    AdditiveIdentityFailed {
        a: R,
        got: R,
    },
    MultiplicativeIdentityFailed {
        a: R,
        got: R,
    },
    CharacteristicTwoFailed {
        a: R,
        got: R,
    },
    DistributivityFailed {
        a: R,
        b: R,
        c: R,
        got: R,
        expected: R,
    },
    InverseFailed {
        a: R,
        got: R,
    },
    IdempotencyFailed {
        a: R,
        got: R,
    },
}

// â”€â”€â”€ Validators â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

/// Validate all characteristic 2 laws for a given set of witness elements.
pub fn validate_gf2_laws<R: CharacteristicTwo + Field + std::fmt::Debug + PartialEq>(
    witnesses: &[R],
) -> Result<(), Gf2Violation<R>> {
    witnesses.iter().try_for_each(|a| {
        let add_zero = a.add(&R::zero());
        (add_zero == *a)
            .then_some(())
            .ok_or_else(|| Gf2Violation::AdditiveIdentityFailed {
                a: a.clone(),
                got: add_zero,
            })?;

        let mul_one = a.mul(&R::one());
        (mul_one == *a).then_some(()).ok_or_else(|| {
            Gf2Violation::MultiplicativeIdentityFailed {
                a: a.clone(),
                got: mul_one,
            }
        })?;

        let a_plus_a = a.add(a);
        (a_plus_a == R::zero()).then_some(()).ok_or_else(|| {
            Gf2Violation::CharacteristicTwoFailed {
                a: a.clone(),
                got: a_plus_a,
            }
        })?;

        if !a.is_zero() {
            let inv_product = a.mul(&a.try_inv().expect("nonzero field element must invert"));
            (inv_product == R::one())
                .then_some(())
                .ok_or_else(|| Gf2Violation::InverseFailed {
                    a: a.clone(),
                    got: inv_product,
                })?;
        }

        let a_squared = a.mul(a);
        (a_squared == *a)
            .then_some(())
            .ok_or_else(|| Gf2Violation::IdempotencyFailed {
                a: a.clone(),
                got: a_squared,
            })?;

        Ok(())
    })?;

    witnesses.iter().try_for_each(|a| {
        witnesses.iter().try_for_each(|b| {
            witnesses.iter().try_for_each(|c| {
                let got = a.mul(&b.add(c));
                let expected = a.mul(b).add(&a.mul(c));
                (got == expected)
                    .then_some(())
                    .ok_or_else(|| Gf2Violation::DistributivityFailed {
                        a: a.clone(),
                        b: b.clone(),
                        c: c.clone(),
                        got,
                        expected,
                    })
            })
        })
    })?;

    Ok(())
}

// â”€â”€â”€ Tests â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn actual_gf2_laws_hold() {
        let witnesses = vec![Gf2::new(0), Gf2::new(1)];
        validate_gf2_laws(&witnesses).expect("Gf2 must satisfy field laws");
    }

    // â”€â”€ Broken mock negative-path tests â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

    #[derive(Debug, Clone, PartialEq)]
    struct BrokenGf2(u8);

    impl Semiring for BrokenGf2 {
        fn zero() -> Self {
            BrokenGf2(0)
        }
        fn one() -> Self {
            BrokenGf2(1)
        }
        fn add(&self, rhs: &Self) -> Self {
            BrokenGf2(self.0 | rhs.0)
        } // broken: OR not XOR
        fn mul(&self, rhs: &Self) -> Self {
            BrokenGf2(self.0 & rhs.0)
        }
        fn is_zero(&self) -> bool {
            self.0 == 0
        }
    }

    impl Ring for BrokenGf2 {
        fn neg(&self) -> Self {
            BrokenGf2(self.0)
        }
    }

    impl Field for BrokenGf2 {
        fn try_inv(&self) -> Option<Self> {
            (!self.is_zero()).then_some(BrokenGf2(1))
        }
    }

    impl CharacteristicTwo for BrokenGf2 {}

    #[test]
    fn broken_gf2_fails_characteristic_two() {
        let witnesses = vec![BrokenGf2(0), BrokenGf2(1)];
        let res = validate_gf2_laws(&witnesses);
        assert!(matches!(
            res,
            Err(Gf2Violation::CharacteristicTwoFailed { .. })
        ));
    }
}
// --- end source: omega_engine_v0.0.1__validation__algebra__scalars__validation_gf2.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__validation_gf2.rs bytes=5057 sha256=60429723638d80d70c0c1bf26c77b762bb7f28389c7e6b79ecd113a6403eb419
// Validation: GF(2) Field laws — scalars/gf2_arithmetic.rs.

use crate::obstruction_engine::algebra::scalars::gf2_arithmetic::{CharacteristicTwo, Gf2};
use crate::obstruction_engine::algebra::scalars::ring::{Field, Ring, Semiring};

// ─── Violation types ─────────────────────────────────────────

#[derive(Debug, Clone, PartialEq)]
pub enum Gf2Violation<R: std::fmt::Debug> {
    AdditiveIdentityFailed {
        a: R,
        got: R,
    },
    MultiplicativeIdentityFailed {
        a: R,
        got: R,
    },
    CharacteristicTwoFailed {
        a: R,
        got: R,
    },
    DistributivityFailed {
        a: R,
        b: R,
        c: R,
        got: R,
        expected: R,
    },
    InverseFailed {
        a: R,
        got: R,
    },
    IdempotencyFailed {
        a: R,
        got: R,
    },
}

// ─── Validators ──────────────────────────────────────────────

/// Validate all characteristic 2 laws for a given set of witness elements.
pub fn validate_gf2_laws<R: CharacteristicTwo + Field + std::fmt::Debug + PartialEq>(
    witnesses: &[R],
) -> Result<(), Gf2Violation<R>> {
    witnesses.iter().try_for_each(|a| {
        let add_zero = a.add(&R::zero());
        (add_zero == *a)
            .then_some(())
            .ok_or_else(|| Gf2Violation::AdditiveIdentityFailed {
                a: a.clone(),
                got: add_zero,
            })?;

        let mul_one = a.mul(&R::one());
        (mul_one == *a).then_some(()).ok_or_else(|| {
            Gf2Violation::MultiplicativeIdentityFailed {
                a: a.clone(),
                got: mul_one,
            }
        })?;

        let a_plus_a = a.add(a);
        (a_plus_a == R::zero()).then_some(()).ok_or_else(|| {
            Gf2Violation::CharacteristicTwoFailed {
                a: a.clone(),
                got: a_plus_a,
            }
        })?;

        if !a.is_zero() {
            let inv_product = a.mul(&a.try_inv().expect("nonzero field element must invert"));
            (inv_product == R::one())
                .then_some(())
                .ok_or_else(|| Gf2Violation::InverseFailed {
                    a: a.clone(),
                    got: inv_product,
                })?;
        }

        let a_squared = a.mul(a);
        (a_squared == *a)
            .then_some(())
            .ok_or_else(|| Gf2Violation::IdempotencyFailed {
                a: a.clone(),
                got: a_squared,
            })?;

        Ok(())
    })?;

    witnesses.iter().try_for_each(|a| {
        witnesses.iter().try_for_each(|b| {
            witnesses.iter().try_for_each(|c| {
                let got = a.mul(&b.add(c));
                let expected = a.mul(b).add(&a.mul(c));
                (got == expected)
                    .then_some(())
                    .ok_or_else(|| Gf2Violation::DistributivityFailed {
                        a: a.clone(),
                        b: b.clone(),
                        c: c.clone(),
                        got,
                        expected,
                    })
            })
        })
    })?;

    Ok(())
}

// ─── Tests ───────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn actual_gf2_laws_hold() {
        let witnesses = vec![Gf2::new(0), Gf2::new(1)];
        validate_gf2_laws(&witnesses).expect("Gf2 must satisfy field laws");
    }

    // ── Broken mock negative-path tests ─────────────────────

    #[derive(Debug, Clone, PartialEq)]
    struct BrokenGf2(u8);

    impl Semiring for BrokenGf2 {
        fn zero() -> Self {
            BrokenGf2(0)
        }
        fn one() -> Self {
            BrokenGf2(1)
        }
        fn add(&self, rhs: &Self) -> Self {
            BrokenGf2(self.0 | rhs.0)
        } // broken: OR not XOR
        fn mul(&self, rhs: &Self) -> Self {
            BrokenGf2(self.0 & rhs.0)
        }
        fn is_zero(&self) -> bool {
            self.0 == 0
        }
    }

    impl Ring for BrokenGf2 {
        fn neg(&self) -> Self {
            BrokenGf2(self.0)
        }
    }

    impl Field for BrokenGf2 {
        fn try_inv(&self) -> Option<Self> {
            (!self.is_zero()).then_some(BrokenGf2(1))
        }
    }

    impl CharacteristicTwo for BrokenGf2 {}

    #[test]
    fn broken_gf2_fails_characteristic_two() {
        let witnesses = vec![BrokenGf2(0), BrokenGf2(1)];
        let res = validate_gf2_laws(&witnesses);
        assert!(matches!(
            res,
            Err(Gf2Violation::CharacteristicTwoFailed { .. })
        ));
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__validation_gf2.rs
