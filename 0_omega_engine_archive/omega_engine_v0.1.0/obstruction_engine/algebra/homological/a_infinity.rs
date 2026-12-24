// A∞-Algebra — Layer 3 of the algebra tower.
//
// An A∞-algebra generalizes DGA by replacing strict associativity
// with a coherent system of higher multiplications m_n satisfying
// the Stasheff identities.

use super::chain_complex::ChainComplex;
use crate::obstruction_engine::algebra::scalars::ring::Ring;

// ============================================================================
// A∞-Algebra
// ============================================================================

/// An A∞-algebra over a ring R.
///
/// Provides higher multiplications m_n for n ≥ 1 where:
///   - m_1 is the differential
///   - m_2 is the product (not necessarily associative)
///   - m_3 witnesses the failure of associativity
///   - Higher m_n encode coherent homotopies
///
/// Law: Stasheff identity for each arity n.
pub trait AInfinityAlgebra<R: Ring>: ChainComplex<R> {
    /// The n-ary multiplication m_n(x_1, ..., x_n).
    fn m(&self, n: usize, xs: &[Self::Element]) -> Self::Element;

    /// Stasheff identity check for arity n.
    ///
    /// ∑_{i+j=n+1} ∑_k (-1)^{...} m_i(x_1,...,m_j(x_k,...),...)  = 0
    ///
    /// Returns true if the identity holds for the given elements.
    fn check_stasheff(&self, n: usize, xs: &[Self::Element]) -> bool;
}

// ============================================================================
// A∞-Morphism
// ============================================================================

/// An A∞-morphism between two A∞-algebras.
///
/// A collection of maps f_n: A^⊗n → B satisfying compatibility
/// with the Stasheff identities.
pub trait AInfinityMorphism<R: Ring> {
    type Source: AInfinityAlgebra<R>;
    type Target: AInfinityAlgebra<R>;

    /// The n-th component of the morphism.
    fn f(
        &self,
        n: usize,
        xs: &[<Self::Source as ChainComplex<R>>::Element],
    ) -> <Self::Target as ChainComplex<R>>::Element;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::algebra::linear::module::{Graded, Module};

    // ── Mock element ────────────────────────────────────────

    #[derive(Clone, Debug, PartialEq)]
    struct Elem {
        value: i64,
        deg: i32,
    }

    impl Module<i64> for Elem {
        fn zero_module() -> Self {
            Elem { value: 0, deg: 0 }
        }
        fn add_mod(&self, rhs: &Self) -> Self {
            Elem {
                value: self.value + rhs.value,
                deg: self.deg,
            }
        }
        fn neg_mod(&self) -> Self {
            Elem {
                value: -self.value,
                deg: self.deg,
            }
        }
        fn scale(&self, r: &i64) -> Self {
            Elem {
                value: self.value * r,
                deg: self.deg,
            }
        }
    }

    impl Graded for Elem {
        type Degree = i32;
        fn degree(&self) -> i32 {
            self.deg
        }
    }

    // ── Strict A∞: only m1 (=0) and m2 (=multiply) are nontrivial ──

    struct StrictAInfinity;

    impl ChainComplex<i64> for StrictAInfinity {
        type Element = Elem;
        fn differential(&self, _x: &Elem) -> Elem {
            Elem::zero_module()
        }
    }

    impl AInfinityAlgebra<i64> for StrictAInfinity {
        fn m(&self, n: usize, xs: &[Elem]) -> Elem {
            match n {
                1 => self.differential(&xs[0]),
                2 => Elem {
                    value: xs[0].value * xs[1].value,
                    deg: xs[0].deg + xs[1].deg,
                },
                _ => Elem::zero_module(), // strict: all higher products vanish
            }
        }

        fn check_stasheff(&self, n: usize, xs: &[Elem]) -> bool {
            // For a strict A∞ (=DGA), the Stasheff identity at n=2 is:
            //   m1(m2(a,b)) + m2(m1(a),b) + m2(a,m1(b)) = 0
            // Since m1=0 here, this is trivially satisfied.
            // At n=3: m2(m2(a,b),c) - m2(a,m2(b,c)) + m3(...) = 0
            // Since m3=0 and m2 is associative (integer mult), this holds.
            match n {
                2 => {
                    let m1_m2 = self.differential(&self.m(2, xs));
                    let m2_m1_left = self.m(2, &[self.differential(&xs[0]), xs[1].clone()]);
                    let m2_m1_right = self.m(2, &[xs[0].clone(), self.differential(&xs[1])]);
                    m1_m2
                        .add_mod(&m2_m1_left)
                        .add_mod(&m2_m1_right)
                        .is_zero_mod()
                }
                3 => {
                    // (ab)c - a(bc) + m3(a,b,c) = 0
                    let ab_c = self.m(
                        2,
                        &[self.m(2, &[xs[0].clone(), xs[1].clone()]), xs[2].clone()],
                    );
                    let a_bc = self.m(
                        2,
                        &[xs[0].clone(), self.m(2, &[xs[1].clone(), xs[2].clone()])],
                    );
                    let m3 = self.m(3, xs);
                    ab_c.add_mod(&a_bc.neg_mod()).add_mod(&m3).is_zero_mod()
                }
                _ => true, // higher arities trivially vanish
            }
        }
    }

    // ── Broken A∞: m3 is nonzero, breaks Stasheff at n=3 ───

    struct BrokenAInfinity;

    impl ChainComplex<i64> for BrokenAInfinity {
        type Element = Elem;
        fn differential(&self, _x: &Elem) -> Elem {
            Elem::zero_module()
        }
    }

    impl AInfinityAlgebra<i64> for BrokenAInfinity {
        fn m(&self, n: usize, xs: &[Elem]) -> Elem {
            match n {
                1 => Elem::zero_module(),
                2 => Elem {
                    value: xs[0].value * xs[1].value,
                    deg: xs[0].deg + xs[1].deg,
                },
                3 => Elem { value: 999, deg: 0 }, // nonzero m3 breaks associativity
                _ => Elem::zero_module(),
            }
        }

        fn check_stasheff(&self, n: usize, xs: &[Elem]) -> bool {
            match n {
                3 => {
                    let ab_c = self.m(
                        2,
                        &[self.m(2, &[xs[0].clone(), xs[1].clone()]), xs[2].clone()],
                    );
                    let a_bc = self.m(
                        2,
                        &[xs[0].clone(), self.m(2, &[xs[1].clone(), xs[2].clone()])],
                    );
                    let m3 = self.m(3, xs);
                    ab_c.add_mod(&a_bc.neg_mod()).add_mod(&m3).is_zero_mod()
                }
                _ => true,
            }
        }
    }

    // ── Tests ───────────────────────────────────────────────

    #[test]
    fn strict_dga_as_ainfinity_has_trivial_higher_products() {
        let alg = StrictAInfinity;
        let xs = vec![
            Elem { value: 2, deg: 0 },
            Elem { value: 3, deg: 0 },
            Elem { value: 5, deg: 0 },
        ];
        assert!(alg.m(3, &xs).is_zero_mod());
        assert!(alg.m(4, &xs).is_zero_mod());
    }

    #[test]
    fn check_stasheff_true_for_strict_mock_at_n2() {
        let alg = StrictAInfinity;
        let xs = vec![Elem { value: 2, deg: 1 }, Elem { value: 3, deg: 1 }];
        assert!(alg.check_stasheff(2, &xs));
    }

    #[test]
    fn check_stasheff_true_for_strict_mock_at_n3() {
        let alg = StrictAInfinity;
        let xs = vec![
            Elem { value: 2, deg: 0 },
            Elem { value: 3, deg: 0 },
            Elem { value: 5, deg: 0 },
        ];
        assert!(alg.check_stasheff(3, &xs));
    }

    #[test]
    fn check_stasheff_false_for_broken_mock_at_n3() {
        let alg = BrokenAInfinity;
        let xs = vec![
            Elem { value: 2, deg: 0 },
            Elem { value: 3, deg: 0 },
            Elem { value: 5, deg: 0 },
        ];
        assert!(!alg.check_stasheff(3, &xs));
    }

    #[test]
    fn strict_m2_is_multiplication() {
        let alg = StrictAInfinity;
        let a = Elem { value: 4, deg: 1 };
        let b = Elem { value: 7, deg: 2 };
        let result = alg.m(2, &[a, b]);
        assert_eq!(result.value, 28);
        assert_eq!(result.deg, 3);
    }
}
