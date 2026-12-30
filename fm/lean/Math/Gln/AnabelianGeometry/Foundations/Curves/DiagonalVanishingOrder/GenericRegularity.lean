import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.GenericDiagonalValue
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.ValueCriterion
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaLevelOne.ZeroSection
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.Statement
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem mem_place_of_genericPoint {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (P : C.CurvePlace₂) (hP : C.IsGenericPointOver L P) (f : C.F) (hf : f ∈ C.FunctionSubfieldOver L) : f ∈ P.1 := by
  by_contra hfP
  have hi : f⁻¹ ∈ P.1 := (P.1.mem_or_inv_mem f).resolve_left hfP
  have hlt : P.1.valuation f⁻¹ < 1 := by
    have h1 : 1 < P.1.valuation f := by
      rw [← not_le, P.1.valuation_le_one_iff]; exact hfP
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h1
  by_cases hc : f⁻¹ ∈ algebraMap Ω C.F '' (L : Set Ω)
  · obtain ⟨c, -, hc⟩ := hc
    apply hfP
    have : f = algebraMap Ω C.F c⁻¹ := by rw [map_inv₀, hc, inv_inv]
    rw [this]; exact P.2.1 _
  · exact hP f⁻¹ (inv_mem hf) hc ⟨hi, 0, L.zero_mem, by simpa using hlt⟩

theorem regularOfFiniteSpecializations_of_genericPointSpecializes (hX : GenericPointSpecializes) : RegularOfFiniteSpecializations := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJ C hC hNH S hΔ hπ hS hO hF x x₀ hx₀ V hP g hg hall
  haveI : IsAlgClosed Ω := hU.2.2.1
  by_contra hgV
  obtain ⟨s₂, hs₂, hct⟩ := hX p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hO hF x x₀ hx₀ V hP
  have hGp : C.IsGenericPointOver (k0 K k Ω) S.P₂ := hS.2.2.2.2.2.1.1
  have hiV : g⁻¹ ∈ V.1 := (V.1.mem_or_inv_mem g).resolve_left hgV
  have hlt : V.1.valuation g⁻¹ < 1 := by
    have h1 : 1 < V.1.valuation g := by
      rw [← not_le, V.1.valuation_le_one_iff]; exact hgV
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h1
  have hiF : g⁻¹ ∈ C.FunctionSubfieldOver (k0 K k Ω) := inv_mem hg
  have h0 : C.vl V g⁻¹ = 0 := ExactOrderQuotient.placeValue_eq_zero_of_valuation_lt_one V hlt
  have hto := hct g⁻¹ hiF hiV
  rw [h0] at hto
  have hcj : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC.1
  have hFF : B.IsFunField Ω C.F := hC.1.1
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base Ω C.F hFF).2.1 S.P₂
  have hg2 := mem_place_of_genericPoint C _ S.P₂ hGp g hg
  have hi2 := mem_place_of_genericPoint C _ S.P₂ hGp g⁻¹ hiF
  have hg0 : g ≠ 0 := by rintro rfl; exact hgV V.1.zero_mem
  have hm : C.vl S.P₂ g * C.vl S.P₂ g⁻¹ = 1 := by
    rw [← Cv.placeValue_mul hcj ht hg2 hi2, mul_inv_cancel₀ hg0, Cv.placeValue_one₂]
  obtain ⟨ha, hra⟩ := hto
  have hb := hall s₂ hs₂ hct
  have hprod : (⟨C.vl S.P₂ g, hb⟩ : s₂.w) * ⟨C.vl S.P₂ g⁻¹, ha⟩ = 1 := Subtype.ext hm
  have := congrArg s₂.ρ hprod
  rw [map_mul, hra, mul_zero, map_one] at this
  exact zero_ne_one this

end PadicSections.G
