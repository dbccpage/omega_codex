import Mathlib

namespace PadicSections
namespace G.BernoulliDigitMixedDifference

variable {R : Type} [CommRing R]

noncomputable def bernoulliOneOfFraction (m : ℤ) (D : ℕ) : R :=
  ((m % (D : ℤ) : ℤ) : R) * Ring.inverse (D : R) - Ring.inverse (2 : R)

def jj {p : ℕ} (φ : ZMod p → ZMod p → R) (j : ZMod p × ZMod p) : R :=
  φ j.1 j.2 - φ (j.1 - 1) j.2 - φ j.1 (j.2 - 1) + φ (j.1 - 1) (j.2 - 1)

def dig (p N : ℕ) (a : ZMod N) : ZMod p := ((p * a.val / N : ℕ) : ZMod p)

noncomputable def cc (p N : ℕ) [NeZero p] [NeZero N] (φ : ZMod p → ZMod p → R) (f : ZMod N × ZMod N → R) : R :=
  Ring.inverse (p : R) * ∑ x : ZMod N × ZMod N, f x *
    ∑ j : ZMod p × ZMod p, jj φ j *
      bernoulliOneOfFraction ((x.1.val : ℤ) * p - (j.1.val : ℤ) * N) (p * N) *
      bernoulliOneOfFraction ((x.2.val : ℤ) * p - (j.2.val : ℤ) * N) (p * N)

end G.BernoulliDigitMixedDifference

open G.BernoulliDigitMixedDifference in
def CocycleVanishesOnIntersection : Prop :=
  ∀ (R : Type) [CommRing R] (p l k : ℕ), [NeZero p] → [NeZero (l ^ k)] → p.Prime → l.Prime → p ≠ l → 1 ≤ k →
    IsUnit (2 : R) → IsUnit (p : R) → IsUnit (l : R) → IsUnit ((l - 1 : ℕ) : R) →
    ∀ (φ : ZMod p → ZMod p → R) (f : ZMod (l ^ k) × ZMod (l ^ k) → R),
      (∀ x : ZMod (l ^ k) × ZMod (l ^ k), x.1 = 0 ∨ x.2 = 0 → f x = 0) →
      (∀ a, ∑ b, f (a, b) = 0) → (∀ b, ∑ a, f (a, b) = 0) →
      (∀ x : ZMod (l ^ k) × ZMod (l ^ k), (p : R) * f ((p : ZMod (l ^ k)) * x.1, (p : ZMod (l ^ k)) * x.2) = f x) →
      (∀ x : ZMod (l ^ k) × ZMod (l ^ k), x.1 ≠ 0 → x.2 ≠ 0 →
        ∑ i ∈ Finset.range (orderOf (p : ZMod (l ^ k))),
          Ring.inverse (p : R) ^ i *
            φ (dig p (l ^ k) ((p : ZMod (l ^ k)) ^ i * x.1)) (dig p (l ^ k) ((p : ZMod (l ^ k)) ^ i * x.2)) = 0) →
      cc p (l ^ k) φ f = 0

end PadicSections
