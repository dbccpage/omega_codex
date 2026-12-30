import Mathlib

namespace PadicSections
namespace G

open Polynomial

variable {F F₁ : Type} [Field F] [Field F₁] [Algebra F F₁]

theorem minpoly_kummer_eq_X_pow_sub_C {l : ℕ} (hl : l.Prime) {f : F} {y : F₁} (hy : y ^ l = algebraMap F F₁ f)
    (hf : ∀ b : F, b ^ l ≠ f) : minpoly F y = X ^ l - C f := by
  have hirr : Irreducible (X ^ l - C f) := X_pow_sub_C_irreducible_of_prime hl hf
  have hmon : (X ^ l - C f).Monic := monic_X_pow_sub_C f hl.ne_zero
  refine (minpoly.eq_of_irreducible_of_monic hirr ?_ hmon).symm
  simp [hy]

theorem adjoin_kummerRoot_eq_top_of_finrank {l : ℕ} (hl : l.Prime) {f : F} {y : F₁} (hy : y ^ l = algebraMap F F₁ f)
    (hf : ∀ b : F, b ^ l ≠ f) (hdim : Module.finrank F F₁ = l) :
    IntermediateField.adjoin F {y} = ⊤ := by
  have hfin : FiniteDimensional F F₁ := Module.finite_of_finrank_pos (by rw [hdim]; exact hl.pos)
  have hint : IsIntegral F y := IsIntegral.of_finite F y
  have h1 : Module.finrank F (IntermediateField.adjoin F {y}) = l := by
    rw [IntermediateField.adjoin.finrank hint, minpoly_kummer_eq_X_pow_sub_C hl hy hf, natDegree_X_pow_sub_C]
  apply IntermediateField.eq_of_le_of_finrank_eq le_top
  rw [h1, IntermediateField.finrank_top', hdim]


theorem kummer_exists_eq_sum_mul_pow {l : ℕ} (hl : l.Prime) {f : F} {y : F₁} (hy : y ^ l = algebraMap F F₁ f)
    (hf : ∀ b : F, b ^ l ≠ f) (hdim : Module.finrank F F₁ = l) (x : F₁) :
    ∃ g : ℕ → F, x = ∑ i ∈ Finset.range l, algebraMap F F₁ (g i) * y ^ i := by
  have hfin : FiniteDimensional F F₁ := Module.finite_of_finrank_pos (by rw [hdim]; exact hl.pos)
  have hint : IsIntegral F y := IsIntegral.of_finite F y
  have hx : x ∈ (IntermediateField.adjoin F {y}).toSubalgebra := by
    rw [IntermediateField.mem_toSubalgebra, adjoin_kummerRoot_eq_top_of_finrank hl hy hf hdim]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, rfl⟩ := hx
  have hmon : (X ^ l - C f).Monic := monic_X_pow_sub_C f hl.ne_zero
  set q := p %ₘ (X ^ l - C f)
  have hq : aeval y p = aeval y q := by
    conv_lhs => rw [← modByMonic_add_div p (X ^ l - C f)]
    simp [q, hy]
  have hdeg : q.natDegree < l := by
    have h := natDegree_modByMonic_lt p hmon (by
      intro h1
      have := congrArg natDegree h1
      rw [natDegree_X_pow_sub_C, natDegree_one] at this
      exact hl.ne_zero this)
    rwa [natDegree_X_pow_sub_C] at h
  refine ⟨q.coeff, ?_⟩
  show aeval y p = _
  rw [hq, aeval_eq_sum_range' hdeg]
  simp [Algebra.smul_def]

theorem kummer_coeff_eq_zero_of_sum_mul_pow_eq_zero {l : ℕ} (hl : l.Prime) {f : F} {y : F₁} (hy : y ^ l = algebraMap F F₁ f)
    (hf : ∀ b : F, b ^ l ≠ f) (hdim : Module.finrank F F₁ = l) (g : ℕ → F)
    (h0 : ∑ i ∈ Finset.range l, algebraMap F F₁ (g i) * y ^ i = 0) :
    ∀ i < l, g i = 0 := by
  have hfin : FiniteDimensional F F₁ := Module.finite_of_finrank_pos (by rw [hdim]; exact hl.pos)
  have hint : IsIntegral F y := IsIntegral.of_finite F y
  set p : F[X] := ∑ i ∈ Finset.range l, C (g i) * X ^ i
  have hp : aeval y p = 0 := by
    rw [← h0]; simp [p]
  have hpdeg : p.degree < l := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast Finset.mem_range.1 hi)
  have hpz : p = 0 := by
    by_contra hne
    have h1 := minpoly.degree_le_of_ne_zero F y hne hp
    rw [minpoly_kummer_eq_X_pow_sub_C hl hy hf, degree_X_pow_sub_C hl.pos] at h1
    exact absurd (lt_of_le_of_lt h1 hpdeg) (lt_irrefl _)
  intro i hi
  have := congrArg (fun r => r.coeff i) hpz
  simp only [p, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rwa [Finset.sum_ite_eq (Finset.range l) i, if_pos (Finset.mem_range.2 hi)] at this

end G
end PadicSections
