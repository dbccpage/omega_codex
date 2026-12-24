// L∞-Algebra — Layer 3 of the algebra tower.
//
// An L∞-algebra (homotopy Lie algebra) generalizes dg Lie algebras
// by replacing the strict Jacobi identity with coherent higher brackets
// l_n satisfying the generalized Jacobi identities.

use super::chain_complex::ChainComplex;
use crate::obstruction_engine::algebra::scalars::ring::Ring;

// ============================================================================
// L∞-Algebra
// ============================================================================

/// An L∞-algebra over a ring R.
///
/// Provides higher brackets l_n for n ≥ 1 where:
///   - l_1 is the differential
///   - l_2 is the Lie bracket (graded-antisymmetric)
///   - l_3 witnesses the failure of the Jacobi identity
///   - Higher l_n encode coherent homotopies
///
/// Law: Generalized Jacobi identity for each arity n.
pub trait LInfinityAlgebra<R: Ring>: ChainComplex<R> {
    /// The n-ary bracket l_n(x_1, ..., x_n).
    fn l(&self, n: usize, xs: &[Self::Element]) -> Self::Element;

    /// Generalized Jacobi identity check for arity n.
    ///
    /// ∑_{i+j=n+1} ∑_σ χ(σ) l_i(l_j(x_{σ(1)},...), x_{σ(j+1)}, ...) = 0
    ///
    /// Returns true if the identity holds for the given elements.
    fn check_generalized_jacobi(&self, n: usize, xs: &[Self::Element]) -> bool;
}

// ============================================================================
// L∞-Morphism
// ============================================================================

/// An L∞-morphism between two L∞-algebras.
pub trait LInfinityMorphism<R: Ring> {
    type Source: LInfinityAlgebra<R>;
    type Target: LInfinityAlgebra<R>;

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

    // ── Strict L∞: l1=0, l2=commutator-like, higher=0 ──────

    struct StrictLInfinity;

    impl ChainComplex<i64> for StrictLInfinity {
        type Element = Elem;
        fn differential(&self, _x: &Elem) -> Elem {
            Elem::zero_module()
        }
    }

    impl LInfinityAlgebra<i64> for StrictLInfinity {
        fn l(&self, n: usize, xs: &[Elem]) -> Elem {
            match n {
                1 => Elem::zero_module(),
                2 => {
                    // Abelian bracket: [a,b] = 0 (trivially satisfies Jacobi)
                    Elem::zero_module()
                }
                _ => Elem::zero_module(),
            }
        }

        fn check_generalized_jacobi(&self, n: usize, xs: &[Elem]) -> bool {
            match n {
                2 => {
                    // l1(l2(a,b)) + l2(l1(a),b) + l2(a,l1(b)) = 0
                    let l1_l2 = self.differential(&self.l(2, xs));
                    let l2_l1a_b = self.l(2, &[self.differential(&xs[0]), xs[1].clone()]);
                    let l2_a_l1b = self.l(2, &[xs[0].clone(), self.differential(&xs[1])]);
                    l1_l2.add_mod(&l2_l1a_b).add_mod(&l2_a_l1b).is_zero_mod()
                }
                3 => {
                    // Jacobi: l2(l2(a,b),c) + cyclic + l3(a,b,c) = 0
                    let ab = self.l(2, &[xs[0].clone(), xs[1].clone()]);
                    let bc = self.l(2, &[xs[1].clone(), xs[2].clone()]);
                    let ca = self.l(2, &[xs[2].clone(), xs[0].clone()]);
                    let j1 = self.l(2, &[ab, xs[2].clone()]);
                    let j2 = self.l(2, &[bc, xs[0].clone()]);
                    let j3 = self.l(2, &[ca, xs[1].clone()]);
                    let l3 = self.l(3, xs);
                    j1.add_mod(&j2).add_mod(&j3).add_mod(&l3).is_zero_mod()
                }
                _ => true,
            }
        }
    }

    // ── Broken L∞: l3 nonzero, breaks Jacobi at n=3 ────────

    struct BrokenLInfinity;

    impl ChainComplex<i64> for BrokenLInfinity {
        type Element = Elem;
        fn differential(&self, _x: &Elem) -> Elem {
            Elem::zero_module()
        }
    }

    impl LInfinityAlgebra<i64> for BrokenLInfinity {
        fn l(&self, n: usize, xs: &[Elem]) -> Elem {
            match n {
                1 => Elem::zero_module(),
                2 => Elem::zero_module(),
                3 => Elem { value: 777, deg: 0 }, // breaks Jacobi
                _ => Elem::zero_module(),
            }
        }

        fn check_generalized_jacobi(&self, n: usize, xs: &[Elem]) -> bool {
            match n {
                3 => {
                    let ab = self.l(2, &[xs[0].clone(), xs[1].clone()]);
                    let bc = self.l(2, &[xs[1].clone(), xs[2].clone()]);
                    let ca = self.l(2, &[xs[2].clone(), xs[0].clone()]);
                    let j1 = self.l(2, &[ab, xs[2].clone()]);
                    let j2 = self.l(2, &[bc, xs[0].clone()]);
                    let j3 = self.l(2, &[ca, xs[1].clone()]);
                    let l3 = self.l(3, xs);
                    j1.add_mod(&j2).add_mod(&j3).add_mod(&l3).is_zero_mod()
                }
                _ => true,
            }
        }
    }

    // ── Tests ───────────────────────────────────────────────

    #[test]
    fn strict_linfinity_has_trivial_higher_brackets() {
        let alg = StrictLInfinity;
        let xs = vec![
            Elem { value: 2, deg: 0 },
            Elem { value: 3, deg: 0 },
            Elem { value: 5, deg: 0 },
        ];
        assert!(alg.l(3, &xs).is_zero_mod());
        assert!(alg.l(4, &xs).is_zero_mod());
    }

    #[test]
    fn generalized_jacobi_true_for_strict_mock_at_n2() {
        let alg = StrictLInfinity;
        let xs = vec![Elem { value: 2, deg: 1 }, Elem { value: 3, deg: 1 }];
        assert!(alg.check_generalized_jacobi(2, &xs));
    }

    #[test]
    fn generalized_jacobi_true_for_strict_mock_at_n3() {
        let alg = StrictLInfinity;
        let xs = vec![
            Elem { value: 2, deg: 0 },
            Elem { value: 3, deg: 0 },
            Elem { value: 5, deg: 0 },
        ];
        assert!(alg.check_generalized_jacobi(3, &xs));
    }

    #[test]
    fn generalized_jacobi_false_for_broken_mock_at_n3() {
        let alg = BrokenLInfinity;
        let xs = vec![
            Elem { value: 2, deg: 0 },
            Elem { value: 3, deg: 0 },
            Elem { value: 5, deg: 0 },
        ];
        assert!(!alg.check_generalized_jacobi(3, &xs));
    }

    #[test]
    fn strict_l2_bracket_is_abelian() {
        let alg = StrictLInfinity;
        let a = Elem { value: 4, deg: 1 };
        let b = Elem { value: 7, deg: 2 };
        assert!(alg.l(2, &[a, b]).is_zero_mod());
    }
}
