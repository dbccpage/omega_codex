import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCover.FixedFunctions

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem valuation_le_one_iff_of_comap {C₀ Cm : Cv k Ω} (j : C₀.F →ₐ[Ω] Cm.F) {W : Cm.CurvePlace₂} {V : C₀.CurvePlace₂}
    (hV : V.1 = W.1.comap (j : C₀.F →+* Cm.F)) (x : C₀.F) :
    V.1.valuation x ≤ 1 ↔ W.1.valuation (j x) ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, hV]
  rfl

theorem valuation_lt_one_iff_of_comap {C₀ Cm : Cv k Ω} (j : C₀.F →ₐ[Ω] Cm.F) {W : Cm.CurvePlace₂} {V : C₀.CurvePlace₂}
    (hV : V.1 = W.1.comap (j : C₀.F →+* Cm.F)) (x : C₀.F) :
    V.1.valuation x < 1 ↔ W.1.valuation (j x) < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hjx : j x ≠ 0 := by simpa using hx
  have h1 := valuation_le_one_iff_of_comap j hV x
  have h2 := valuation_le_one_iff_of_comap j hV x⁻¹
  rw [map_inv₀, map_inv₀, map_inv₀] at h2
  have hv0 : V.1.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hw0 : W.1.valuation (j x) ≠ 0 := (Valuation.ne_zero_iff _).mpr hjx
  rw [inv_le_one₀ (zero_lt_iff.mpr hv0), inv_le_one₀ (zero_lt_iff.mpr hw0)] at h2
  constructor
  · intro h
    exact lt_of_le_of_ne (h1.mp h.le) fun he => absurd (h2.mpr he.ge) (not_le.mpr h)
  · intro h
    exact lt_of_le_of_ne (h1.mpr h.le) fun he => absurd (h2.mp he.ge) (not_le.mpr h)

theorem isUnif_map_of_isUnif_map {C₀ Cm : Cv k Ω} (j : C₀.F →ₐ[Ω] Cm.F) {W : Cm.CurvePlace₂} {V : C₀.CurvePlace₂}
    (hV : V.1 = W.1.comap (j : C₀.F →+* Cm.F)) {h τ : C₀.F} (hh : B.IsUnif W (j h))
    (hτ : B.IsUnif V τ) : B.IsUnif W (j τ) := by
  have hτ0 : τ ≠ 0 := fun h0 => B.Voc_unif_ne_zero V hτ (by rw [h0, map_zero])
  have hjτ0 : j τ ≠ 0 := by simpa using hτ0
  have hhV : V.1.valuation h < 1 := (valuation_lt_one_iff_of_comap j hV h).mpr hh.1
  have hle : V.1.valuation h ≤ V.1.valuation τ := hτ.2 h hhV
  have hq : V.1.valuation (h / τ) ≤ 1 := by
    rw [map_div₀]
    exact div_le_one_of_le₀ hle zero_le'
  have hq' := (valuation_le_one_iff_of_comap j hV (h / τ)).mp hq
  rw [map_div₀, map_div₀] at hq'
  have hjle : W.1.valuation (j h) ≤ W.1.valuation (j τ) := by
    have hpos : 0 < W.1.valuation (j τ) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hjτ0)
    exact (div_le_one₀ hpos).mp hq'
  exact ⟨(valuation_lt_one_iff_of_comap j hV τ).mp hτ.1, fun a ha => (hh.2 a ha).trans hjle⟩

end A

end PadicSections.G.Mv
