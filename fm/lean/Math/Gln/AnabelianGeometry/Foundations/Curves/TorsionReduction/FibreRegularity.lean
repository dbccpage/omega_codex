import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionReduction.Units

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem valuation_mul_pow_div_pow_eq_one_on_fibre [IsAlgClosed Ω] (C : Cv K Ω) (hF : B.IsFunField Ω C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
    (P0 Q0 : C.CurvePlace₂) (τ σ f : C.F) (Df : C.Dv) (m : ℕ) (hτU : B.IsUnif P0 τ) (hσU : B.IsUnif Q0 σ)
    (exists_place_above₆ : ∀ x, rp x = P0 → (x ≠ P0 → x.1.valuation τ = 1) ∧ (x ≠ Q0 → x.1.valuation σ = 1))
    (hDf : B.IsDivOf Ω C.F f Df)
    (hD : ∀ x, rp x = P0 → Df x = (if x = Q0 then (m : ℤ) else 0) - (if x = P0 then (m : ℤ) else 0))
    (x : C.CurvePlace₂) (hx : rp x = P0) : x.1.valuation (f * τ ^ m / σ ^ m) = 1 := by
  have hτ0 : P0.1.valuation τ ≠ 0 := B.Voc_unif_ne_zero P0 hτU
  have hσ0 : Q0.1.valuation σ ≠ 0 := B.Voc_unif_ne_zero Q0 hσU
  obtain ⟨hτ1, hσ1⟩ := exists_place_above₆ x hx
  have hDx := hD x hx
  rw [map_div₀, map_mul, map_pow, map_pow]
  by_cases hxP : x = P0
  · subst hxP
    by_cases hxQ : x = Q0
    · subst hxQ
      simp only [if_true, sub_self] at hDx
      rw [hDf x τ hτU, hDx, zpow_zero, one_mul, place_valuation_eq_of_isUnif hσU hτU,
        div_self (pow_ne_zero _ hτ0)]
    · simp only [if_neg hxQ, if_true, zero_sub] at hDx
      rw [hDf x τ hτU, hDx, hσ1 hxQ, one_pow, div_one, zpow_neg, zpow_natCast,
        inv_mul_cancel₀ (pow_ne_zero _ hτ0)]
  · by_cases hxQ : x = Q0
    · subst hxQ
      simp only [if_neg hxP, if_true, sub_zero] at hDx
      rw [hDf x σ hσU, hDx, hτ1 hxP, one_pow, mul_one, zpow_natCast,
        div_self (pow_ne_zero _ hσ0)]
    · simp only [if_neg hxP, if_neg hxQ, sub_zero] at hDx
      obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 x
      rw [hDf x t ht, hDx, zpow_zero, hτ1 hxP, hσ1 hxQ]; simp

end PadicSections.G.ThetaVarieties
