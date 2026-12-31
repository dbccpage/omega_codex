import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

section
variable {K : Type} [Field K] (q : ℕ) (y : K)

def IsPowerBasisOverPowers : Prop :=
  (∀ x : K, ∃ c : Fin q → K, x = ∑ i, c i ^ q * y ^ (i : ℕ)) ∧
  ∀ c : Fin q → K, ∑ i, c i ^ q * y ^ (i : ℕ) = 0 → ∀ i, c i = 0

variable {q y}

def PsiConstantCoeff (hD : IsPowerBasisOverPowers q y) (hq : 0 < q) (x : K) : K := (hD.1 x).choose ⟨0, hq⟩

variable (hfr : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q)
include hfr

theorem sub_pow_frobenius_exponent (a b : K) : (a - b) ^ q = a ^ q - b ^ q := by
  have := hfr (a - b) b
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem coeff_unique_of_isPowerBasisOverPowers (hD : IsPowerBasisOverPowers q y) {c c' : Fin q → K}
    (h : ∑ i, c i ^ q * y ^ (i : ℕ) = ∑ i, c' i ^ q * y ^ (i : ℕ)) : c = c' := by
  have h0 : ∑ i, (c i - c' i) ^ q * y ^ (i : ℕ) = 0 := by
    simp only [sub_pow_frobenius_exponent hfr, sub_mul, Finset.sum_sub_distrib, h, sub_self]
  funext i
  exact sub_eq_zero.1 (hD.2 _ h0 i)

theorem psiConstantCoeff_sum₂ (hD : IsPowerBasisOverPowers q y) (hq : 0 < q) (c : Fin q → K) :
    PsiConstantCoeff hD hq (∑ i, c i ^ q * y ^ (i : ℕ)) = c ⟨0, hq⟩ := by
  unfold PsiConstantCoeff
  have := (hD.1 (∑ i, c i ^ q * y ^ (i : ℕ))).choose_spec
  rw [coeff_unique_of_isPowerBasisOverPowers hfr hD this.symm]

theorem psiConstantCoeff_add (hD : IsPowerBasisOverPowers q y) (hq : 0 < q) (a b : K) :
    PsiConstantCoeff hD hq (a + b) = PsiConstantCoeff hD hq a + PsiConstantCoeff hD hq b := by
  obtain ⟨c, rfl⟩ := hD.1 a
  obtain ⟨c', rfl⟩ := hD.1 b
  have e : ∑ i, c i ^ q * y ^ (i : ℕ) + ∑ i, c' i ^ q * y ^ (i : ℕ) =
      ∑ i, (c i + c' i) ^ q * y ^ (i : ℕ) := by
    rw [← Finset.sum_add_distrib]; simp only [hfr, add_mul]
  rw [e, psiConstantCoeff_sum₂ hfr hD hq, psiConstantCoeff_sum₂ hfr hD hq, psiConstantCoeff_sum₂ hfr hD hq]

theorem psiConstantCoeff_mul (hD : IsPowerBasisOverPowers q y) (hq : 0 < q) (a x : K) :
    PsiConstantCoeff hD hq (a ^ q * x) = a * PsiConstantCoeff hD hq x := by
  obtain ⟨c, rfl⟩ := hD.1 x
  have e : a ^ q * ∑ i, c i ^ q * y ^ (i : ℕ) = ∑ i, (a * c i) ^ q * y ^ (i : ℕ) := by
    rw [Finset.mul_sum]; simp only [mul_pow, mul_assoc]
  rw [e, psiConstantCoeff_sum₂ hfr hD hq, psiConstantCoeff_sum₂ hfr hD hq]

theorem psiConstantCoeff_one (hD : IsPowerBasisOverPowers q y) (hq : 0 < q) : PsiConstantCoeff hD hq 1 = 1 := by
  have e : (1 : K) = ∑ i : Fin q, (if i = ⟨0, hq⟩ then (1 : K) else 0) ^ q * y ^ (i : ℕ) := by
    rw [Finset.sum_eq_single ⟨0, hq⟩]
    · simp
    · intro b _ hb; simp [hb, zero_pow hq.ne']
    · simp
  conv_lhs => rw [e]
  rw [psiConstantCoeff_sum₂ hfr hD hq]; simp

theorem psiConstantCoeff_zero (hD : IsPowerBasisOverPowers q y) (hq : 0 < q) : PsiConstantCoeff hD hq 0 = 0 := by
  have := psiConstantCoeff_add hfr hD hq 0 0
  rw [add_zero] at this
  linear_combination -this

end

end Hzk
end G
end PadicSections
