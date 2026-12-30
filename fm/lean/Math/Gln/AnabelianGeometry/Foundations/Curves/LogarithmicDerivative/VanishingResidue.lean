import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Part05
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.CoefficientLinearMap
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.UniformizerPowerCoefficients
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.PlaceValue
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.SameDivisor

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties CharacterProjectionAdditive

theorem mem_riemannRochSpace_sub_point_of_residue_eq_zero (hCa0 : CartierOperatorStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (Q : C.CurvePlace₂) (τ : C.F)
    (hτ : B.IsUnif Q τ) (D : C.Dv) (h : C.F) (hh : h ∈ B.LSp D) (hDQ : D Q = Δ.K₀ Q)
    (hOm : h ∈ Δ.FormsWithBoundedPoles 0) (hev : Δ.rs Q (τ⁻¹ * h) = 0) : h ∈ B.LSp (D - C.pnt Q) := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hCf := laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hc : C.HasLaurentCoefficients := fun V t ht => hCf V t ht
  have hvτ := B.Voc_unif_ne_zero Q hτ
  have hτ0 := uniformizer_ne_zero₄ hτ
  have hdτ := derivation_uniformizer_ne_zero₂ Δ hτ
  have hdτv : Q.1.valuation (Δ.dr τ) = Q.1.valuation τ ^ (-Δ.K₀ Q) := Δ.hK Q τ hτ
  rw [PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃] at hh ⊢
  intro V t ht
  by_cases hV : V = Q
  · subst hV
    have hpq : (D - C.pnt V) V = Δ.K₀ V - 1 := by
      simp [Cv.pnt, hDQ]
    rw [hpq, CoefficientLinearMap.unif_eq ht hτ]
    have hOm' := (PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.1 (show h ∈ B.LSp (Δ.K₀ + 0) from hOm)) V τ hτ
    simp only [add_zero] at hOm'
    set f := h / Δ.dr τ with hf
    have hfv : V.1.valuation f ≤ 1 := by
      rw [hf, map_div₀, hdτv]
      calc V.1.valuation h / V.1.valuation τ ^ (-Δ.K₀ V)
          ≤ V.1.valuation τ ^ (-Δ.K₀ V) / V.1.valuation τ ^ (-Δ.K₀ V) := by
            gcongr; exact zero_le'
        _ = 1 := div_self (zpow_ne_zero _ hvτ)
    have hfV : f ∈ V.1 := (ValuationSubring.valuation_le_one_iff _ _).1 hfv
    have h1 := ((hCa0 p K k Ω hp hU C hC Δ).2.2.2.2.2.2 V (τ⁻¹ * h)).2 τ hτ
    rw [hev] at h1
    have h2 : τ⁻¹ * h / Δ.dr τ = τ ^ (-(1 : ℤ)) * f := by rw [hf, zpow_neg_one]; ring
    rw [h2] at h1
    have h3 := LaurentCoefficientShift.shift hc hτ 1 0 f
    rw [zero_add] at h3
    rw [h3] at h1
    have h4 : C.vl V f = 0 := by rw [(hCf V τ hτ).2.2.2 f hfV]; exact h1.symm
    have h5 := C.valuation_sub_placeValue_lt_one_of_mem hC.1 hΩ V hfV
    rw [h4, map_zero, sub_zero] at h5
    have h6 : V.1.valuation f ≤ V.1.valuation τ := hτ.2 f h5
    have hhf : h = f * Δ.dr τ := by rw [hf]; field_simp
    rw [hhf, map_mul, hdτv]
    calc V.1.valuation f * V.1.valuation τ ^ (-Δ.K₀ V) ≤ V.1.valuation τ * V.1.valuation τ ^ (-Δ.K₀ V) := by
          gcongr
      _ = V.1.valuation τ ^ (-(Δ.K₀ V - 1)) := by
          rw [← zpow_one_add₀ hvτ]; congr 1; ring
  · have hpq : (D - C.pnt Q) V = D V := by
      simp [Cv.pnt, Ne.symm hV]
    rw [hpq]
    exact hh V t ht

end PadicSections.G.Mv
