import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.AlgebraicDependence

noncomputable section

open Classical Polynomial

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem mem_place_of_transcendental_placeValue (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (L : IntermediateField K Ω)
    (hLD : ∀ (π : Ω →ₗ[L] L) (n : ℕ) (a : Fin n → Ω) (x : Fin n → C.F),
      (∀ i, x i ∈ C.FunctionSubfieldOver L) → ∑ i, a i • x i = 0 → ∑ i, ((π (a i) : L) : Ω) • x i = 0)
    (V : C.CurvePlace₂) {t : C.F} (htL : t ∈ C.FunctionSubfieldOver L) (htP : t ∈ V.1)
    (htc : t ∉ Set.range (algebraMap Ω C.F)) (htr : Transcendental L (C.vl V t)) :
    ∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 := by
  intro f hf
  by_contra hfP
  obtain ⟨n, q, hqL, hq0, hrel⟩ := C.exists_polynomial_relation_coeff_mem hF L hLD htL hf htc
  have h1 : 1 < V.1.valuation f :=
    lt_of_not_ge fun h => hfP ((V.1.valuation_le_one_iff f).1 h)
  have hA : ∀ i, aeval t (q i) ∈ V.1 := fun i => (C.placeValue_aeval hF hΩ V htP (q i)).1
  have hA1 : ∀ i, V.1.valuation (aeval t (q i)) ≤ 1 := fun i =>
    (V.1.valuation_le_one_iff _).2 (hA i)
  have hunit : ∀ i, q i ≠ 0 → V.1.valuation (aeval t (q i)) = 1 := by
    intro i hi
    refine C.valuation_eq_one_of_placeValue_ne_zero₂ hF hΩ V (hA i) ?_
    rw [(C.placeValue_aeval hF hΩ V htP (q i)).2]
    intro h
    exact htr (isAlgebraic_of_coeff_mem_of_aeval_eq_zero L (hqL i) hi h)
  have hf0 : V.1.valuation f ≠ 0 := ne_of_gt (lt_trans zero_lt_one h1)
  suffices H : ∀ m, (∃ i ≤ m, q i ≠ 0) →
      ∑ i ∈ Finset.range (m + 1), aeval t (q i) * f ^ i = 0 → False from H n hq0 hrel
  intro m
  induction m with
  | zero =>
    rintro ⟨i, hi, hqi⟩ h
    have hi0 : i = 0 := Nat.le_zero.1 hi
    subst hi0
    rw [Finset.sum_range_one, pow_zero, mul_one] at h
    have := hunit 0 hqi
    rw [h, map_zero] at this
    exact zero_ne_one this
  | succ m ih =>
    intro hex h
    by_cases hqm : q (m + 1) = 0
    · rw [Finset.sum_range_succ, hqm, map_zero, zero_mul, add_zero] at h
      obtain ⟨i, hi, hqi⟩ := hex
      refine ih ⟨i, ?_, hqi⟩ h
      rcases Nat.lt_or_ge i (m + 1) with h' | h'
      · omega
      · have : i = m + 1 := le_antisymm hi h'
        subst this
        exact absurd hqm hqi
    · rw [Finset.sum_range_succ] at h
      have hlt : V.1.valuation (∑ i ∈ Finset.range (m + 1), aeval t (q i) * f ^ i) <
          V.1.valuation f ^ (m + 1) := by
        refine Valuation.map_sum_lt _ (pow_ne_zero _ hf0) fun i hi => ?_
        rw [map_mul, map_pow]
        calc V.1.valuation (aeval t (q i)) * V.1.valuation f ^ i ≤ 1 * V.1.valuation f ^ i :=
              mul_le_mul_left (hA1 i) _
          _ = V.1.valuation f ^ i := one_mul _
          _ < V.1.valuation f ^ (m + 1) := pow_lt_pow_right₀ h1 (Finset.mem_range.1 hi)
      have heq : ∑ i ∈ Finset.range (m + 1), aeval t (q i) * f ^ i =
          -(aeval t (q (m + 1)) * f ^ (m + 1)) := eq_neg_of_add_eq_zero_left h
      rw [heq, Valuation.map_neg, map_mul, map_pow, hunit _ hqm, one_mul] at hlt
      exact lt_irrefl _ hlt

end Cv

end PadicSections.G.ThetaVarieties
