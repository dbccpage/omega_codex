import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.CentreBaseChange
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ThetaVarieties.SpecializationComposition

theorem baseField_le_pointField_pointField {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} {C : Cv K Ω} (S : Sf T C C) :
    S.E₀ (k0 K k Ω) ≤ C.ptF (C.ptF (k0 K k Ω) S.P₂) S.P₁ := by
  have hkL : k0 K k Ω ≤ C.ptF (k0 K k Ω) S.P₂ := fun c hc => IntermediateField.subset_adjoin K _ (Or.inl hc)
  refine sup_le ?_ ?_
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro a (ha | ⟨f, hf, hfV, rfl⟩)
    · exact IntermediateField.subset_adjoin K _ (Or.inl (hkL ha))
    · exact IntermediateField.subset_adjoin K _ (Or.inr ⟨f, functionsOver_mono₃ C hkL hf, hfV, rfl⟩)
  · intro a ha
    exact IntermediateField.subset_adjoin K _ (Or.inl ha)

theorem diagonal_places_agree_on_base (hLD : PlaceDivisorFirstStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {h : ℕ} {T : ThetaVarietyData K Ω} (C : Cv K Ω) (hC : C.IsCurveModel) (S : Sf T C C) (hS : S.IsAdmissible₂ k p) (x : S.X) (x₀ : T.M)
    (s₁ s' : Sp Ω) (h1 : S.Dvx (k0 K k Ω) x s₁ x₀) (h2 : S.Dvx (k0 K k Ω) x s' x₀)
    (ψ c : Ω) (hψ : ψ ∈ S.E₀ (k0 K k Ω)) (hc : s₁.SpecializesTo₂ ψ c) : s'.SpecializesTo₂ ψ c := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hcj : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hC.1).2.1 W
  have hG2 := hS.2.2.2.2.2.1
  set L := C.ptF (k0 K k Ω) S.P₂
  obtain ⟨⟨F, ⟨hF, hFv⟩, -⟩, -⟩ := ((genericValuesStatement_holds p K k Ω hp hU C hC L).2 S.P₁).2.1 hG2.2 ψ (baseField_le_pointField_pointField S hψ)
  subst hFv
  have hct : ∀ s : Sp Ω, S.Dvx (k0 K k Ω) x s x₀ → ∀ G ∈ C.FunctionSubfieldOver L, G ∈ S.P₂.1 → s.SpecializesTo₂ (C.vl S.P₁ G) (C.vl S.P₂ G) :=
    fun s hs G hG hG2' => to_vl_of_mem_FL_ptF hLD hp hU C hC S.P₁ S.P₂ s hs.1 hs.2.2.1 hG2.2 G hG hG2'
  have hF2 : F ∈ S.P₂.1 := by
    by_contra hF2
    have hFi : F⁻¹ ∈ S.P₂.1 := (S.P₂.1.mem_or_inv_mem F).resolve_left hF2
    have hlt : S.P₂.1.valuation F⁻¹ < 1 := by
      have h1 : 1 < S.P₂.1.valuation F := by rw [← not_le, S.P₂.1.valuation_le_one_iff]; exact hF2
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
    have t0 := hct s₁ h1 F⁻¹ (inv_mem hF) hFi
    rw [ExactOrderQuotient.placeValue_eq_zero_of_valuation_lt_one S.P₂ hlt] at t0
    have hF0 : F ≠ 0 := by rintro rfl; exact hF2 S.P₂.1.zero_mem
    have hreg : ∀ G ∈ C.FunctionSubfieldOver L, G ∈ S.P₁.1 := fun G hG => mem_place_of_genericPoint C L S.P₁ hG2.2 G hG
    have hv0 : C.vl S.P₁ F ≠ 0 := by
      intro h0; apply hF0
      refine eq_of_value_eq_at_generic_point C hcj hun L S.P₁ hG2.2 hF (zero_mem _) ?_
      rw [h0]; simpa using (value_algebraMap₂ C S.P₁ 0).symm
    rw [(value_inv_of_ne_zero C hcj hun S.P₁ (hreg F hF) hv0).2] at t0
    have := to_mul s₁ hc t0
    rw [mul_inv_cancel₀ hv0, mul_zero] at this
    exact one_ne_zero (to_unique s₁ this (ImplicitDifferentiationAtPlace.to_one s₁)).symm
  rw [to_unique s₁ hc (hct s₁ h1 F hF hF2)]
  exact hct s' h2 F hF hF2

end PadicSections.G
