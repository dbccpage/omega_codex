import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

namespace PadicSections

open Polynomial in
noncomputable def BinomialProductPolynomial (p a c : ℕ) : Polynomial (ZMod p) :=
  (-1 : Polynomial (ZMod p)) ^ a *
    ∑ j ∈ Finset.range (a + 1), C ((c.choose (a - j) * (p - 1 - c).choose j : ℕ) : ZMod p) * X ^ j

open Polynomial in
def BinomialPolynomialDegrees : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a c : ℕ), a < p → c < p →
    BinomialProductPolynomial p a c ≠ 0 ∧ (BinomialProductPolynomial p a c).natTrailingDegree = a - c ∧
    (BinomialProductPolynomial p a c).natDegree = min a (p - 1 - c) ∧
    BinomialProductPolynomial p 0 c = 1 ∧ BinomialProductPolynomial p (p - 1) (p - 1) = 1 ∧ BinomialProductPolynomial p (p - 1) 0 = X ^ (p - 1) ∧
    (BinomialProductPolynomial p a c).eval 1 = 1

open Polynomial in
def TripodFamilyFiniteFieldLemma : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (F : Type) [Field F] [Fintype F] [CharP F p],
    Fintype.card F = p ^ n →
    ∀ (A C : ℕ), 0 < A → A < p ^ n - 1 → 0 < C → C < p ^ n - 1 → ∀ y : F,
      -(∑ z : F, z ^ A * (z - 1) ^ C * (z - y) ^ (p ^ n - 1 - C)) =
        ∏ r ∈ Finset.range n,
          ((BinomialProductPolynomial p (A / p ^ r % p) (C / p ^ r % p)).eval₂ (ZMod.castHom (dvd_refl p) F) y) ^ (p ^ r)

end PadicSections
