import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.DerivationConstants
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.FiniteSumRepresentation

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem cartier_coordinate_pow₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
    (p : ℕ) [hp : Fact p.Prime] [CharP C.F p]
    (h1 : ∀ h : C.F, Δ.CartierOperator p h ^ p = -((⇑Δ.dr)^[p - 1] h))
    (hmul : ∀ f h : C.F, Δ.CartierOperator p (f ^ p * h) = f * Δ.CartierOperator p h) (m : ℕ) (hm : m ≤ 2 * p - 2) :
    Δ.CartierOperator p (Δ.t₀ ^ m) = if m = p - 1 then 1 else 0 := by
  have hp2 := hp.out.two_le
  have small : ∀ m < p, Δ.CartierOperator p (Δ.t₀ ^ m) = if m = p - 1 then 1 else 0 := by
    intro m hmp
    by_cases he : m = p - 1
    · rw [if_pos he]
      apply frobenius_inj C.F p
      simp only [frobenius_def, one_pow]
      rw [h1, he, (iterate_deriv_coordinate_pow Δ (p - 1)).1, wilson_factorial_cast_eq_neg_one (C := C) p, neg_neg]
    · rw [if_neg he]
      have hlt : m < p - 1 := by omega
      have := h1 (Δ.t₀ ^ m)
      rw [t_pow_lt Δ hlt, neg_zero] at this
      exact (pow_eq_zero_iff hp.out.ne_zero).1 this
  by_cases hmp : m < p
  · exact small m hmp
  · obtain ⟨r, rfl⟩ : ∃ r, m = p + r := ⟨m - p, by omega⟩
    rw [pow_add, hmul, small r (by omega), if_neg (by omega), if_neg (by omega), mul_zero]

theorem cartier_finset_sum {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
    (Δ : CoordinateDerivation₂ C) (p : ℕ) (hadd : ∀ a b : C.F, Δ.CartierOperator p (a + b) = Δ.CartierOperator p a + Δ.CartierOperator p b)
    {ι : Type} (s : Finset ι) (g : ι → C.F) : Δ.CartierOperator p (∑ i ∈ s, g i) = ∑ i ∈ s, Δ.CartierOperator p (g i) := by
  have h0 : Δ.CartierOperator p 0 = 0 := by
    have := hadd 0 0; simp only [add_zero] at this; linear_combination -this
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, hadd, ih]

theorem cartier_sum_mul_coordinate_pow_eq_coeff {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
    (Δ : CoordinateDerivation₂ C) (p : ℕ) [hp : Fact p.Prime] [CharP C.F p]
    (h1 : ∀ h : C.F, Δ.CartierOperator p h ^ p = -((⇑Δ.dr)^[p - 1] h))
    (hadd : ∀ a b : C.F, Δ.CartierOperator p (a + b) = Δ.CartierOperator p a + Δ.CartierOperator p b)
    (hmul : ∀ f h : C.F, Δ.CartierOperator p (f ^ p * h) = f * Δ.CartierOperator p h) (a : Fin p → C.F) (i : Fin p) :
    Δ.CartierOperator p ((∑ j, a j ^ p * Δ.t₀ ^ (j : ℕ)) * Δ.t₀ ^ (p - 1 - i)) = a i := by
  have hi := i.2
  rw [Finset.sum_mul, cartier_finset_sum Δ p hadd]
  have e : ∀ j : Fin p, Δ.CartierOperator p (a j ^ p * Δ.t₀ ^ (j : ℕ) * Δ.t₀ ^ (p - 1 - i)) =
      a j * (if (j : ℕ) + (p - 1 - i) = p - 1 then 1 else 0) := by
    intro j
    have hj := j.2
    rw [mul_assoc, ← pow_add, hmul, cartier_coordinate_pow₂ Δ p h1 hmul _ (by omega)]
  simp only [e]
  rw [Finset.sum_eq_single i]
  · rw [if_pos (by omega), mul_one]
  · intro j _ hji
    have : (j : ℕ) ≠ i := fun h => hji (Fin.ext h)
    have hj := j.2
    rw [if_neg (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

end PadicSections.G.Mv
