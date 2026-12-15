// --- begin source: omega_engine_v0.0.1__validation__algebra__scalars__validation_ring.rs bytes=9897 sha256=906a6f0b645a9d8b88e212d1125f52a86137fc109c48f316980aa8ff77ea211f
// Validation: Semiring / Ring laws â€” scalars/ring.rs
//
// Bounded exhaustive validation over supplied elements for Semiring and Ring.

use crate::algebra::scalars::ring::{Ring, Semiring};

// â”€â”€â”€ Violation types â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[derive(Debug, Clone, PartialEq)]
pub enum SemiringViolation<R: std::fmt::Debug> {
    AdditiveIdentityFailed { a: R, got: R },
    AdditiveCommutativityFailed { a: R, b: R, ab: R, ba: R },
    AdditiveAssociativityFailed { a: R, b: R, c: R, lhs: R, rhs: R },
    MultiplicativeIdentityLeftFailed { a: R, got: R },
    MultiplicativeIdentityRightFailed { a: R, got: R },
    MultiplicativeAssociativityFailed { a: R, b: R, c: R, lhs: R, rhs: R },
    LeftDistributivityFailed { a: R, b: R, c: R, lhs: R, rhs: R },
    RightDistributivityFailed { a: R, b: R, c: R, lhs: R, rhs: R },
    LeftAnnihilationFailed { a: R, got: R },
    RightAnnihilationFailed { a: R, got: R },
}

#[derive(Debug, Clone, PartialEq)]
pub enum RingViolation<R: std::fmt::Debug> {
    Semiring(SemiringViolation<R>),
    AdditiveInverseFailed { a: R, got: R },
}

// â”€â”€â”€ Validators â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

/// Validate all Semiring laws for a given set of elements.
pub fn validate_semiring_laws<R: Semiring + std::fmt::Debug>(
    elements: &[R],
) -> Result<(), SemiringViolation<R>> {
    for a in elements {
        // Additive identity: a + 0 = a
        let az = a.add(&R::zero());
        if az != *a {
            return Err(SemiringViolation::AdditiveIdentityFailed {
                a: a.clone(),
                got: az,
            });
        }

        // Multiplicative identity (left): a * 1 = a
        let a1 = a.mul(&R::one());
        if a1 != *a {
            return Err(SemiringViolation::MultiplicativeIdentityLeftFailed {
                a: a.clone(),
                got: a1,
            });
        }

        // Multiplicative identity (right): 1 * a = a
        let one_a = R::one().mul(a);
        if one_a != *a {
            return Err(SemiringViolation::MultiplicativeIdentityRightFailed {
                a: a.clone(),
                got: one_a,
            });
        }

        // Left annihilation: a * 0 = 0
        let a0 = a.mul(&R::zero());
        if !a0.is_zero() {
            return Err(SemiringViolation::LeftAnnihilationFailed {
                a: a.clone(),
                got: a0,
            });
        }

        // Right annihilation: 0 * a = 0
        let z_a = R::zero().mul(a);
        if !z_a.is_zero() {
            return Err(SemiringViolation::RightAnnihilationFailed {
                a: a.clone(),
                got: z_a,
            });
        }
    }

    // Pairwise laws
    for a in elements {
        for b in elements {
            // Additive commutativity: a + b = b + a
            let ab = a.add(b);
            let ba = b.add(a);
            if ab != ba {
                return Err(SemiringViolation::AdditiveCommutativityFailed {
                    a: a.clone(),
                    b: b.clone(),
                    ab,
                    ba,
                });
            }

            for c in elements {
                // Additive associativity: (a + b) + c = a + (b + c)
                let lhs_aa = a.add(b).add(c);
                let rhs_aa = a.add(&b.add(c));
                if lhs_aa != rhs_aa {
                    return Err(SemiringViolation::AdditiveAssociativityFailed {
                        a: a.clone(),
                        b: b.clone(),
                        c: c.clone(),
                        lhs: lhs_aa,
                        rhs: rhs_aa,
                    });
                }

                // Multiplicative associativity: (a * b) * c = a * (b * c)
                let lhs_ma = a.mul(b).mul(c);
                let rhs_ma = a.mul(&b.mul(c));
                if lhs_ma != rhs_ma {
                    return Err(SemiringViolation::MultiplicativeAssociativityFailed {
                        a: a.clone(),
                        b: b.clone(),
                        c: c.clone(),
                        lhs: lhs_ma,
                        rhs: rhs_ma,
                    });
                }

                // Left distributivity: a * (b + c) = a*b + a*c
                let lhs_ld = a.mul(&b.add(c));
                let rhs_ld = a.mul(b).add(&a.mul(c));
                if lhs_ld != rhs_ld {
                    return Err(SemiringViolation::LeftDistributivityFailed {
                        a: a.clone(),
                        b: b.clone(),
                        c: c.clone(),
                        lhs: lhs_ld,
                        rhs: rhs_ld,
                    });
                }

                // Right distributivity: (a + b) * c = a*c + b*c
                let lhs_rd = a.add(b).mul(c);
                let rhs_rd = a.mul(c).add(&b.mul(c));
                if lhs_rd != rhs_rd {
                    return Err(SemiringViolation::RightDistributivityFailed {
                        a: a.clone(),
                        b: b.clone(),
                        c: c.clone(),
                        lhs: lhs_rd,
                        rhs: rhs_rd,
                    });
                }
            }
        }
    }

    Ok(())
}

/// Validate Ring laws (Semiring + additive inverse) for elements.
pub fn validate_ring_laws<R: Ring + std::fmt::Debug>(
    elements: &[R],
) -> Result<(), RingViolation<R>> {
    validate_semiring_laws(elements).map_err(RingViolation::Semiring)?;

    for a in elements {
        let sum = a.add(&a.neg());
        if !sum.is_zero() {
            return Err(RingViolation::AdditiveInverseFailed {
                a: a.clone(),
                got: sum,
            });
        }
    }
    Ok(())
}

// â”€â”€â”€ Tests â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn i64_semiring_laws_hold() {
        let elements: Vec<i64> = vec![0, 1, -1, 2, -3, 7];
        validate_semiring_laws(&elements).expect("i64 must satisfy semiring laws");
    }

    #[test]
    fn i64_ring_laws_hold() {
        let elements: Vec<i64> = vec![0, 1, -1, 2, -3, 7];
        validate_ring_laws(&elements).expect("i64 must satisfy ring laws");
    }

    #[test]
    fn f64_semiring_laws_hold() {
        let elements: Vec<f64> = vec![0.0, 1.0, -1.0, 2.5, -3.7];
        validate_semiring_laws(&elements).expect("f64 must satisfy semiring laws");
    }

    #[test]
    fn f64_ring_laws_hold() {
        let elements: Vec<f64> = vec![0.0, 1.0, -1.0, 2.5, -3.7];
        validate_ring_laws(&elements).expect("f64 must satisfy ring laws");
    }

    // â”€â”€ Broken mock negative-path tests â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

    #[derive(Debug, Clone, PartialEq)]
    struct BrokenSemiring(i64);

    impl Semiring for BrokenSemiring {
        fn zero() -> Self {
            BrokenSemiring(0)
        }
        fn one() -> Self {
            BrokenSemiring(1)
        }
        fn add(&self, other: &Self) -> Self {
            BrokenSemiring(self.0 + other.0)
        }
        fn mul(&self, other: &Self) -> Self {
            BrokenSemiring(self.0 * other.0 + 1)
        } // breaks associativity
        fn is_zero(&self) -> bool {
            self.0 == 0
        }
    }

    #[test]
    fn broken_semiring_fails_multiplicative_associativity() {
        let elements = vec![BrokenSemiring(2), BrokenSemiring(3)];
        let res = validate_semiring_laws(&elements);
        assert!(res.is_err());
    }

    #[derive(Debug, Clone, PartialEq)]
    struct BrokenRing(i64);

    impl Semiring for BrokenRing {
        fn zero() -> Self {
            BrokenRing(0)
        }
        fn one() -> Self {
            BrokenRing(1)
        }
        fn add(&self, other: &Self) -> Self {
            BrokenRing(self.0 + other.0)
        }
        fn mul(&self, other: &Self) -> Self {
            BrokenRing(self.0 * other.0)
        }
        fn is_zero(&self) -> bool {
            self.0 == 0
        }
    }

    impl Ring for BrokenRing {
        fn neg(&self) -> Self {
            BrokenRing(self.0)
        } // broken: neg is identity, not negation
    }

    #[test]
    fn broken_ring_fails_additive_inverse() {
        let elements = vec![BrokenRing(1), BrokenRing(2)];
        let res = validate_ring_laws(&elements);
        assert!(matches!(
            res,
            Err(RingViolation::AdditiveInverseFailed { .. })
        ));
    }
}
// --- end source: omega_engine_v0.0.1__validation__algebra__scalars__validation_ring.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__validation_ring.rs bytes=7805 sha256=4b0979be3d0ce5ae5a6a3084e2d9c9fc968489ce8ef9dd558b9cabb0a0f6a4ab
// Validation: Semiring / Ring laws — scalars/ring.rs
//
// Bounded exhaustive validation over supplied elements for Semiring and Ring.

use crate::obstruction_engine::algebra::scalars::ring::{Semiring, Ring};

// ─── Violation types ─────────────────────────────────────────

#[derive(Debug, Clone, PartialEq)]
pub enum SemiringViolation<R: std::fmt::Debug> {
    AdditiveIdentityFailed { a: R, got: R },
    AdditiveCommutativityFailed { a: R, b: R, ab: R, ba: R },
    AdditiveAssociativityFailed { a: R, b: R, c: R, lhs: R, rhs: R },
    MultiplicativeIdentityLeftFailed { a: R, got: R },
    MultiplicativeIdentityRightFailed { a: R, got: R },
    MultiplicativeAssociativityFailed { a: R, b: R, c: R, lhs: R, rhs: R },
    LeftDistributivityFailed { a: R, b: R, c: R, lhs: R, rhs: R },
    RightDistributivityFailed { a: R, b: R, c: R, lhs: R, rhs: R },
    LeftAnnihilationFailed { a: R, got: R },
    RightAnnihilationFailed { a: R, got: R },
}

#[derive(Debug, Clone, PartialEq)]
pub enum RingViolation<R: std::fmt::Debug> {
    Semiring(SemiringViolation<R>),
    AdditiveInverseFailed { a: R, got: R },
}

// ─── Validators ──────────────────────────────────────────────

/// Validate all Semiring laws for a given set of elements.
pub fn validate_semiring_laws<R: Semiring + std::fmt::Debug>(
    elements: &[R],
) -> Result<(), SemiringViolation<R>> {
    for a in elements {
        // Additive identity: a + 0 = a
        let az = a.add(&R::zero());
        if az != *a {
            return Err(SemiringViolation::AdditiveIdentityFailed { a: a.clone(), got: az });
        }

        // Multiplicative identity (left): a * 1 = a
        let a1 = a.mul(&R::one());
        if a1 != *a {
            return Err(SemiringViolation::MultiplicativeIdentityLeftFailed { a: a.clone(), got: a1 });
        }

        // Multiplicative identity (right): 1 * a = a
        let one_a = R::one().mul(a);
        if one_a != *a {
            return Err(SemiringViolation::MultiplicativeIdentityRightFailed { a: a.clone(), got: one_a });
        }

        // Left annihilation: a * 0 = 0
        let a0 = a.mul(&R::zero());
        if !a0.is_zero() {
            return Err(SemiringViolation::LeftAnnihilationFailed { a: a.clone(), got: a0 });
        }

        // Right annihilation: 0 * a = 0
        let z_a = R::zero().mul(a);
        if !z_a.is_zero() {
            return Err(SemiringViolation::RightAnnihilationFailed { a: a.clone(), got: z_a });
        }
    }

    // Pairwise laws
    for a in elements {
        for b in elements {
            // Additive commutativity: a + b = b + a
            let ab = a.add(b);
            let ba = b.add(a);
            if ab != ba {
                return Err(SemiringViolation::AdditiveCommutativityFailed { a: a.clone(), b: b.clone(), ab, ba });
            }

            for c in elements {
                // Additive associativity: (a + b) + c = a + (b + c)
                let lhs_aa = a.add(b).add(c);
                let rhs_aa = a.add(&b.add(c));
                if lhs_aa != rhs_aa {
                    return Err(SemiringViolation::AdditiveAssociativityFailed { a: a.clone(), b: b.clone(), c: c.clone(), lhs: lhs_aa, rhs: rhs_aa });
                }

                // Multiplicative associativity: (a * b) * c = a * (b * c)
                let lhs_ma = a.mul(b).mul(c);
                let rhs_ma = a.mul(&b.mul(c));
                if lhs_ma != rhs_ma {
                    return Err(SemiringViolation::MultiplicativeAssociativityFailed { a: a.clone(), b: b.clone(), c: c.clone(), lhs: lhs_ma, rhs: rhs_ma });
                }

                // Left distributivity: a * (b + c) = a*b + a*c
                let lhs_ld = a.mul(&b.add(c));
                let rhs_ld = a.mul(b).add(&a.mul(c));
                if lhs_ld != rhs_ld {
                    return Err(SemiringViolation::LeftDistributivityFailed { a: a.clone(), b: b.clone(), c: c.clone(), lhs: lhs_ld, rhs: rhs_ld });
                }

                // Right distributivity: (a + b) * c = a*c + b*c
                let lhs_rd = a.add(b).mul(c);
                let rhs_rd = a.mul(c).add(&b.mul(c));
                if lhs_rd != rhs_rd {
                    return Err(SemiringViolation::RightDistributivityFailed { a: a.clone(), b: b.clone(), c: c.clone(), lhs: lhs_rd, rhs: rhs_rd });
                }
            }
        }
    }

    Ok(())
}

/// Validate Ring laws (Semiring + additive inverse) for elements.
pub fn validate_ring_laws<R: Ring + std::fmt::Debug>(
    elements: &[R],
) -> Result<(), RingViolation<R>> {
    validate_semiring_laws(elements).map_err(RingViolation::Semiring)?;

    for a in elements {
        let sum = a.add(&a.neg());
        if !sum.is_zero() {
            return Err(RingViolation::AdditiveInverseFailed { a: a.clone(), got: sum });
        }
    }
    Ok(())
}

// ─── Tests ───────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn i64_semiring_laws_hold() {
        let elements: Vec<i64> = vec![0, 1, -1, 2, -3, 7];
        validate_semiring_laws(&elements).expect("i64 must satisfy semiring laws");
    }

    #[test]
    fn i64_ring_laws_hold() {
        let elements: Vec<i64> = vec![0, 1, -1, 2, -3, 7];
        validate_ring_laws(&elements).expect("i64 must satisfy ring laws");
    }

    #[test]
    fn f64_semiring_laws_hold() {
        let elements: Vec<f64> = vec![0.0, 1.0, -1.0, 2.5, -3.7];
        validate_semiring_laws(&elements).expect("f64 must satisfy semiring laws");
    }

    #[test]
    fn f64_ring_laws_hold() {
        let elements: Vec<f64> = vec![0.0, 1.0, -1.0, 2.5, -3.7];
        validate_ring_laws(&elements).expect("f64 must satisfy ring laws");
    }

    // ── Broken mock negative-path tests ─────────────────────

    #[derive(Debug, Clone, PartialEq)]
    struct BrokenSemiring(i64);

    impl Semiring for BrokenSemiring {
        fn zero() -> Self { BrokenSemiring(0) }
        fn one() -> Self { BrokenSemiring(1) }
        fn add(&self, other: &Self) -> Self { BrokenSemiring(self.0 + other.0) }
        fn mul(&self, other: &Self) -> Self { BrokenSemiring(self.0 * other.0 + 1) } // breaks associativity
        fn is_zero(&self) -> bool { self.0 == 0 }
    }

    #[test]
    fn broken_semiring_fails_multiplicative_associativity() {
        let elements = vec![BrokenSemiring(2), BrokenSemiring(3)];
        let res = validate_semiring_laws(&elements);
        assert!(res.is_err());
    }

    #[derive(Debug, Clone, PartialEq)]
    struct BrokenRing(i64);

    impl Semiring for BrokenRing {
        fn zero() -> Self { BrokenRing(0) }
        fn one() -> Self { BrokenRing(1) }
        fn add(&self, other: &Self) -> Self { BrokenRing(self.0 + other.0) }
        fn mul(&self, other: &Self) -> Self { BrokenRing(self.0 * other.0) }
        fn is_zero(&self) -> bool { self.0 == 0 }
    }

    impl Ring for BrokenRing {
        fn neg(&self) -> Self { BrokenRing(self.0) } // broken: neg is identity, not negation
    }

    #[test]
    fn broken_ring_fails_additive_inverse() {
        let elements = vec![BrokenRing(1), BrokenRing(2)];
        let res = validate_ring_laws(&elements);
        assert!(matches!(res, Err(RingViolation::AdditiveInverseFailed { .. })));
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__validation_ring.rs
