//! TFQ-0650 (PGW-WDP-SC03-PROCESS-COMP).
//!
//! Lean module mirrored on finite instances:
//! `lean4/WitnessedDifference/FiniteProcessComposition.lean` (`mdagger_involutive`,
//! `mdagger_mmul`, `mmul_assoc`, `frobenius_dagger`, `gram_zero`, `madd_zero_right`,
//! `post_mass_eq_readout_numerator`, `post_mass_partition`, `postFactor_compose`,
//! `postFactor_zero`, `unitary_mass_preserving`, `unitary_reversible`, `x_gate_unitary`,
//! `x_gate_transports_basis_factor`, `x_gate_round_trip`, `two_mul_sq`,
//! `two_mul_add_one_sq`, `nat_sq_parity_decomp`, `nat_two_mul_sq_ne_sq`,
//! `int_two_mul_sq_ne_sq`), over `GaussianRat` of `lean4/WitnessedDifference/FiniteHermitianization.lean`
//! and `GMatrix2` of `lean4/WitnessedDifference/FiniteStateEffectReadout.lean`.
//!
//! Legacy source: new, no legacy source (written from the Lean statements).
//!
//! Scalars are exact Gaussian rationals built on this crate's `ExactRat` (reduced `i128`
//! pairs, checked arithmetic; an overflow panics rather than rounds). No floats. The
//! universal matrix identities are checked on a listed finite sample of matrices, and the
//! statement that `2 a² = b²` has no solution with `b ≠ 0` on a bounded box. The matrices
//! are declared finite data; no physical reading is attached. A mirror, not a proof.

use crate::ExactRat;

/// `GaussianRat`: `re + im i` with exact rational parts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GaussianRat {
    pub re: ExactRat,
    pub im: ExactRat,
}

impl GaussianRat {
    /// A Gaussian rational `(a + b i) / d`.
    pub fn new(a: i128, b: i128, d: i128) -> Self {
        GaussianRat { re: ExactRat::new(a, d).unwrap(), im: ExactRat::new(b, d).unwrap() }
    }

    /// `gadd`.
    pub fn add(self, w: Self) -> Self {
        GaussianRat { re: self.re.add(w.re), im: self.im.add(w.im) }
    }

    /// `gmul`.
    pub fn mul(self, w: Self) -> Self {
        GaussianRat {
            re: self.re.mul(w.re).sub(self.im.mul(w.im)),
            im: self.re.mul(w.im).add(self.im.mul(w.re)),
        }
    }

    /// `gconj`.
    pub fn conj(self) -> Self {
        GaussianRat { re: self.re, im: ExactRat::zero().sub(self.im) }
    }

    /// `gnorm`: `re² + im²`.
    pub fn norm(self) -> ExactRat {
        self.re.mul(self.re).add(self.im.mul(self.im))
    }
}

/// `GMatrix2` as `[a00, a01, a10, a11]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GMatrix2(pub [GaussianRat; 4]);

impl GMatrix2 {
    /// A matrix of Gaussian integers from `(re, im)` pairs.
    pub fn ints(e: [(i128, i128); 4]) -> Self {
        GMatrix2(e.map(|(a, b)| GaussianRat::new(a, b, 1)))
    }

    /// `mzero`.
    pub fn zero() -> Self {
        Self::ints([(0, 0); 4])
    }

    /// `midentity`.
    pub fn identity() -> Self {
        Self::ints([(1, 0), (0, 0), (0, 0), (1, 0)])
    }

    /// `madd`.
    pub fn add(self, b: Self) -> Self {
        GMatrix2([0, 1, 2, 3].map(|i| self.0[i].add(b.0[i])))
    }

    /// `mdagger`: conjugate transpose.
    pub fn dagger(self) -> Self {
        GMatrix2([self.0[0].conj(), self.0[2].conj(), self.0[1].conj(), self.0[3].conj()])
    }

    /// `mmul`.
    pub fn mul(self, b: Self) -> Self {
        let (a, b) = (self.0, b.0);
        GMatrix2([
            a[0].mul(b[0]).add(a[1].mul(b[2])),
            a[0].mul(b[1]).add(a[1].mul(b[3])),
            a[2].mul(b[0]).add(a[3].mul(b[2])),
            a[2].mul(b[1]).add(a[3].mul(b[3])),
        ])
    }

    /// `gram A = A† A`.
    pub fn gram(self) -> Self {
        self.dagger().mul(self)
    }

    /// `frobeniusSquare`: the sum of the four entry norms.
    pub fn frobenius_square(self) -> ExactRat {
        self.0.iter().fold(ExactRat::zero(), |acc, z| acc.add(z.norm()))
    }

    /// `postFactor B K = B K†`.
    pub fn post_factor(self, k: Self) -> Self {
        self.mul(k.dagger())
    }
}

/// `xGate`.
pub fn x_gate() -> GMatrix2 {
    GMatrix2::ints([(0, 0), (1, 0), (1, 0), (0, 0)])
}

/// `basisStateFactor`.
pub fn basis_state_factor() -> GMatrix2 {
    GMatrix2::ints([(1, 0), (0, 0), (0, 0), (0, 0)])
}

/// `basisOneFactor`.
pub fn basis_one_factor() -> GMatrix2 {
    GMatrix2::ints([(0, 0), (1, 0), (0, 0), (0, 0)])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample() -> Vec<GMatrix2> {
        let mut out = vec![
            GMatrix2::zero(),
            GMatrix2::identity(),
            x_gate(),
            basis_state_factor(),
            basis_one_factor(),
            GMatrix2::ints([(1, 2), (0, -1), (3, 0), (-2, 1)]),
            GMatrix2::ints([(0, 1), (2, 2), (-1, -1), (4, 0)]),
            GMatrix2([
                GaussianRat::new(1, 1, 2),
                GaussianRat::new(-2, 0, 3),
                GaussianRat::new(0, 5, 7),
                GaussianRat::new(3, -1, 4),
            ]),
        ];
        out.extend(unitaries());
        out
    }

    /// Exact unitaries: X, the phase diag(1, i), and the rational rotation with 3/5, 4/5.
    fn unitaries() -> Vec<GMatrix2> {
        vec![
            x_gate(),
            GMatrix2::ints([(1, 0), (0, 0), (0, 0), (0, 1)]),
            GMatrix2([
                GaussianRat::new(3, 0, 5),
                GaussianRat::new(-4, 0, 5),
                GaussianRat::new(4, 0, 5),
                GaussianRat::new(3, 0, 5),
            ]),
            GMatrix2([
                GaussianRat::new(0, 3, 5),
                GaussianRat::new(4, 0, 5),
                GaussianRat::new(-4, 0, 5),
                GaussianRat::new(0, -3, 5),
            ]),
        ]
    }

    #[test]
    fn dagger_and_product_laws() {
        let s = sample();
        for &a in &s {
            assert_eq!(a.dagger().dagger(), a);
            assert_eq!(a.dagger().frobenius_square(), a.frobenius_square());
            assert_eq!(a.add(GMatrix2::zero()), a);
            assert_eq!(a.post_factor(GMatrix2::zero()), GMatrix2::zero());
            for &b in &s {
                assert_eq!(a.mul(b).dagger(), b.dagger().mul(a.dagger()));
                // post_mass_eq_readout_numerator
                assert_eq!(a.post_factor(b).frobenius_square(), b.mul(a.dagger()).frobenius_square());
                for &c in s.iter().take(8) {
                    assert_eq!(a.mul(b).mul(c), a.mul(b.mul(c)));
                    // postFactor_compose
                    assert_eq!(a.post_factor(b).post_factor(c), a.post_factor(c.mul(b)));
                }
            }
        }
        assert_eq!(GMatrix2::zero().gram(), GMatrix2::zero());
    }

    #[test]
    fn unitary_factors_preserve_mass_and_reverse() {
        for u in unitaries() {
            assert_eq!(u.gram(), GMatrix2::identity());
            for b in sample() {
                assert_eq!(b.post_factor(u).frobenius_square(), b.frobenius_square());
                assert_eq!(b.post_factor(u).post_factor(u.dagger()), b);
            }
        }
        // A non-unitary factor changes the mass.
        let k = basis_state_factor();
        assert_ne!(k.gram(), GMatrix2::identity());
        assert_ne!(
            GMatrix2::identity().post_factor(k).frobenius_square(),
            GMatrix2::identity().frobenius_square()
        );
    }

    #[test]
    fn post_mass_partition_for_complete_pairs() {
        // K = diag(1, 0), L = diag(0, 1): gram K + gram L = identity.
        let k = basis_state_factor();
        let l = GMatrix2::ints([(0, 0), (0, 0), (0, 0), (1, 0)]);
        // A rational complete pair: K = (3/5) U, L = (4/5) V with U, V unitary.
        let scale = |m: GMatrix2, num: i128| {
            GMatrix2(m.0.map(|z| z.mul(GaussianRat::new(num, 0, 5))))
        };
        let us = unitaries();
        for (k, l) in [(k, l), (scale(us[0], 3), scale(us[1], 4)), (scale(us[2], 4), scale(us[3], 3))] {
            assert_eq!(k.gram().add(l.gram()), GMatrix2::identity());
            for b in sample() {
                assert_eq!(
                    b.post_factor(k).frobenius_square().add(b.post_factor(l).frobenius_square()),
                    b.frobenius_square()
                );
            }
        }
    }

    #[test]
    fn x_gate_fixtures() {
        assert_eq!(x_gate().gram(), GMatrix2::identity());
        assert_eq!(basis_state_factor().post_factor(x_gate()), basis_one_factor());
        assert_eq!(
            basis_state_factor().post_factor(x_gate()).post_factor(x_gate().dagger()),
            basis_state_factor()
        );
    }

    #[test]
    fn two_times_a_square_is_not_a_nonzero_square_on_a_box() {
        for k in 0..200u64 {
            assert_eq!((2 * k) * (2 * k), 4 * (k * k));
            assert_eq!((2 * k + 1) * (2 * k + 1), 4 * (k * k) + 4 * k + 1);
            // nat_sq_parity_decomp
            let h = k / 2;
            assert!(
                (k == 2 * h && k * k == 4 * (h * h)) || (k == 2 * h + 1 && k * k == 4 * (h * h) + 4 * h + 1)
            );
        }
        for a in -300i64..=300 {
            for b in -300i64..=300 {
                if b != 0 {
                    assert_ne!(2 * a * a, b * b);
                }
            }
        }
    }
}
