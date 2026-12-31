import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open Polynomial

def normCharacterSum {F C : Type} [Field F] [Fintype F] [CommRing C] (L : Type) [Field L] [Fintype L]
    [Algebra F L] (χ₀ χ₁ χₜ : MulChar F C) (t : F) : C :=
  ∑ x : L, χ₀ (Algebra.norm F x) * χ₁ (Algebra.norm F (x - 1)) *
    χₜ (Algebra.norm F (x - algebraMap F L t))

def characterPowerProductSum {F R : Type} [Field F] [Fintype F] [CommRing R] (ω : MulChar F R) (A B : ℕ)
    (t : F) : R :=
  ∑ x : F, ω x ^ A * ω (x - 1) ^ (Fintype.card F - 1 - A) * ω (x - t) ^ B

def digitPolynomial {F : Type} [Field F] (p d e : ℕ) (t : F) : F :=
  (X ^ d * (X - 1) ^ (p - 1 - d) * (X - C t) ^ e : F[X]).coeff (p - 1)

def CharacterSumRankTwo : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p]
    (χ₀ χ₁ χₜ : MulChar F (PadicAlgCl l)), χ₀ ≠ 1 → χ₁ ≠ 1 → χₜ ≠ 1 → χ₀ * χ₁ * χₜ ≠ 1 →
  ∀ t : F, t ≠ 0 → t ≠ 1 →
    ∃ α β : PadicAlgCl l, α ≠ 0 ∧ β ≠ 0 ∧
      ∀ (L : Type) [Field L] [Fintype L] [Algebra F L] (m : ℕ), Module.finrank F L = m →
        normCharacterSum L χ₀ χ₁ χₜ t = -(α ^ m + β ^ m) ∧
        normCharacterSum L χ₀⁻¹ χ₁⁻¹ χₜ⁻¹ t =
          -(((Fintype.card F : PadicAlgCl l) / α) ^ m + ((Fintype.card F : PadicAlgCl l) / β) ^ m)

def CharacterSumDigitReduction : Prop :=
  ∀ (F R k' : Type) [Field F] [Fintype F] [CommRing R] [CommRing k'] (π : R →+* k') (ι : F →+* k')
    (ω : MulChar F R), (∀ x : F, x ≠ 0 → π (ω x) = ι x) →
  ∀ (p n : ℕ), p.Prime → CharP F p → Fintype.card F = p ^ n →
  ∀ (A B : ℕ), 1 ≤ A → A ≤ Fintype.card F - 2 → 1 ≤ B → B ≤ Fintype.card F - 2 → ∀ t : F,
    π (characterPowerProductSum ω A B t) =
        ι (-∏ i ∈ Finset.range n, digitPolynomial p (A / p ^ i % p) (B / p ^ i % p) t ^ (p ^ i)) ∧
    π (characterPowerProductSum ω A B t * characterPowerProductSum ω (Fintype.card F - 1 - A) (Fintype.card F - 1 - B) t) =
      ι (∏ i ∈ Finset.range n, (digitPolynomial p (A / p ^ i % p) (B / p ^ i % p) t *
        digitPolynomial p (p - 1 - A / p ^ i % p) (p - 1 - B / p ^ i % p) t) ^ (p ^ i))

def CharacterSumRankTwoAndDigits : Prop := CharacterSumRankTwo ∧ CharacterSumDigitReduction

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
