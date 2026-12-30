import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.Main
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.CentreBaseChange
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.PlacesAgree
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalDescent.CoordinateUniformizer
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalDescent.GenericValueNonzero

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem value_zpow_of_ne_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (hcj : C.HasLaurentCoefficients)
    (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t) (V : C.CurvePlace₂) {τ : C.F} (hτ : τ ∈ V.1) (h0 : C.vl V τ ≠ 0)
    (j : ℤ) : τ ^ j ∈ V.1 ∧ C.vl V (τ ^ j) = C.vl V τ ^ j := by
  rcases j with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact ⟨pow_mem hτ n, value_pow_of_mem C hcj hun V hτ n⟩
  · rw [zpow_negSucc, zpow_negSucc]
    have hp := value_pow_of_mem C hcj hun V hτ (n + 1)
    have hne : C.vl V (τ ^ (n + 1)) ≠ 0 := by rw [hp]; exact pow_ne_zero _ h0
    have := value_inv_of_ne_zero C hcj hun V (pow_mem hτ (n + 1)) hne
    exact ⟨this.1, by rw [this.2, hp]⟩

theorem leading_terms_base_field (hLD : PlaceDivisorFirstStatement) (hDe2 : DerivationStatementTwo) : LeadingTermsBaseField := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x x₀ hx₀ s₁ hD e he he0
  have hC0 : C.IsCurveModel := hC'.1
  have : IsAlgClosed Ω := hU.2.2.1
  have hcj : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC0
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hC0.1).2.1 W
  obtain ⟨hsL, -, hct1, -, -⟩ := hD
  set L := C.ptF (k0 K k Ω) S.P₂ with hLd
  have hG2 : G2 C C (k0 K k Ω) S.P₁ S.P₂ := hS'.2.2.2.2.2.1
  have hkL : (k0 K k Ω) ≤ L := fun c hc => IntermediateField.subset_adjoin K _ (Or.inl hc)
  obtain ⟨⟨g, ⟨hg, hgv⟩, -⟩, -⟩ := ((genericValuesStatement_holds p K k Ω hp hU C hC0 L).2 S.P₁).2.1 hG2.2 e (baseField_le_pointField_pointField S he)
  have hg0 : g ≠ 0 := by
    rintro rfl; apply he0; rw [← hgv]
    simpa using value_algebraMap₂ C S.P₁ 0
  have hEt := coordinateParameterAtGenericPoint_holds hDe2 p K k Ω hp hU C hC0 S.Δ₁ S.P₂ hG2.1
  set τ : C.F := S.Δ₁.t₀ - algebraMap Ω C.F (C.vl S.P₂ S.Δ₁.t₀) with hτd
  have hvL : C.vl S.P₂ S.Δ₁.t₀ ∈ L := placeValue_mem_ptF C _ S.P₂ _ hEt.1 hEt.2.1
  have hτL : τ ∈ C.FunctionSubfieldOver L :=
    sub_mem (FL_le_FL_of_le C hkL hEt.1) (Subfield.subset_closure (Or.inr ⟨_, hvL, rfl⟩))
  obtain ⟨Dg, hDg⟩ := (PadicSections.V.CBaseT_base Ω C.F hC0.1).2.2.1 g hg0
  set j : ℤ := Dg S.P₂ with hjd
  have hvg : S.P₂.1.valuation g = S.P₂.1.valuation τ ^ j := hDg S.P₂ τ hEt.2.2
  have hvτ0 : S.P₂.1.valuation τ ≠ 0 := B.Voc_unif_ne_zero S.P₂ hEt.2.2
  have hτ0 : τ ≠ 0 := fun h0 => hvτ0 (by rw [h0, map_zero])
  set u : C.F := g * (τ ^ j)⁻¹ with hud
  have hvu : S.P₂.1.valuation u = 1 := by
    rw [hud, map_mul, map_inv₀, map_zpow₀, hvg]
    exact mul_inv_cancel₀ (zpow_ne_zero _ hvτ0)
  have huL : u ∈ C.FunctionSubfieldOver L := mul_mem hg (inv_mem (zpow_mem hτL j))
  have huP : u ∈ S.P₂.1 := (S.P₂.1.valuation_le_one_iff _).1 (le_of_eq hvu)
  have hvl2 : C.vl S.P₂ u ≠ 0 := by
    intro h0
    have := valuation_sub_value_lt_one_of_uniformizer C hcj hun S.P₂ huP
    rw [h0, map_zero, sub_zero, hvu] at this
    exact lt_irrefl _ this
  have hτP1 : τ ∈ S.P₁.1 := mem_place_of_genericPoint C L S.P₁ hG2.2 τ hτL
  have ht0P1 : S.Δ₁.t₀ ∈ S.P₁.1 := mem_place_of_genericPoint C L S.P₁ hG2.2 _ (FL_le_FL_of_le C hkL hEt.1)
  have hδ : C.vl S.P₁ τ = S.δ S.Δ₁.t₀ := by
    apply Cv.placeValue_eq_of_valuation_sub_lt_one
    have e1 : τ - algebraMap Ω C.F (S.δ S.Δ₁.t₀) = S.Δ₁.t₀ - algebraMap Ω C.F (C.vl S.P₁ S.Δ₁.t₀) := by
      rw [hτd, Sf.δ, map_sub]; ring
    rw [e1]
    exact valuation_sub_value_lt_one_of_uniformizer C hcj hun S.P₁ ht0P1
  have hδ0 : C.vl S.P₁ τ ≠ 0 := value_ne_zero_at_genericPoint C hcj hun L S.P₁ hG2.2 τ hτL hτ0
  have hz := value_zpow_of_ne_zero C hcj hun S.P₁ hτP1 hδ0 j
  have huP1 : u ∈ S.P₁.1 := mem_place_of_genericPoint C L S.P₁ hG2.2 u huL
  have hgu : g = u * τ ^ j := by
    rw [hud, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hτ0), mul_one]
  have he' : e = C.vl S.P₁ u * S.δ S.Δ₁.t₀ ^ j := by
    rw [← hgv, hgu, value_mul_of_mem C hcj hun S.P₁ huP1 hz.1, hz.2, hδ]
  have hto := to_vl_of_mem_FL_ptF hLD hp hU C hC0 S.P₁ S.P₂ s₁ hsL hct1 hG2.2 u huL huP
  have hPt : C.IsRationalPointOver L S.P₂ := (placeDivisorSecondStatement_holds p K k Ω hp hU C hC0 L S.P₂).2 fun f hf hfV =>
    placeValue_mem_ptF C _ S.P₂ f (Subfield.subset_closure (Or.inl hf)) hfV
  obtain ⟨a, haL, ha⟩ := hPt.2 u huL huP
  have hua : C.vl S.P₂ u = a := Cv.placeValue_eq_of_valuation_sub_lt_one ha
  obtain ⟨⟨f, ⟨hf, hfv⟩, -⟩, -⟩ := ((genericValuesStatement_holds p K k Ω hp hU C hC0 (k0 K k Ω)).2 S.P₂).2.1 hG2.1 (C.vl S.P₂ u)
    (by rw [hua]; exact haL)
  have hf0 : f ≠ 0 := by
    rintro rfl; apply hvl2; rw [← hfv]; simpa using value_algebraMap₂ C S.P₂ 0
  refine ⟨j, f, hf0, hf, ?_⟩
  rw [hfv]
  have hδj : S.δ S.Δ₁.t₀ ^ j ≠ 0 := zpow_ne_zero _ (by rw [← hδ]; exact hδ0)
  have e2 : e / S.δ S.Δ₁.t₀ ^ j = C.vl S.P₁ u := by rw [he', mul_div_assoc, div_self hδj, mul_one]
  rw [e2]
  exact hto

end PadicSections.G
