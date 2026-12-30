import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.Statements

noncomputable section

open Classical

namespace PadicSections.G.UnderlyingPlaceValue

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem lt_one_iff {F : Type} [Field F] (V : ValuationSubring F) (x : F) :
    V.valuation x < 1 ↔ (x = 0 ∨ x⁻¹ ∉ V) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h1 := (V.valuation).one_lt_val_iff (inv_ne_zero hx)
    rw [inv_inv] at h1
    rw [← h1, ← not_le, ValuationSubring.valuation_le_one_iff]
    simp [hx]

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem placeBelow_val_eq_comap (hU : CurveMapOnPlacesParts.PlaceBelowExists) {C C₁ : Cv K Ω} (hC : C.IsCurveModel) (hC₁ : C₁.IsCurveModel)
    (j : C.F →ₐ[Ω] C₁.F) (W : C₁.CurvePlace₂) : (und j W).1 = W.1.comap (j : C.F →+* C₁.F) := by
  have h := hU Ω C.F C₁.F hC.1 hC₁.1 j W
  unfold und
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem lift_fix {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c) :
    ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), (C.lift σ).σ f = f := by
  have hC' := hC
  unfold Cv.IsCurveModel at hC'
  obtain ⟨-, -, -, -, -, -, hl, -⟩ := hC'
  intro f hf
  have hle : C.FunctionSubfieldOver (k0 K k Ω) ≤ RingHom.eqLocusField (C.lift σ).σ.toRingHom (RingHom.id C.F) := by
    apply Subfield.closure_le.mpr
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact (hl σ).2 x hx
    · show (C.lift σ).σ (algebraMap Ω C.F a) = algebraMap Ω C.F a
      rw [(hl σ).1 a, hσ a ha]
  exact hle hf

theorem functionsOver_mono₂ (C : Cv K Ω) {L L' : IntermediateField K Ω} (h : L ≤ L') : C.FunctionSubfieldOver L ≤ C.FunctionSubfieldOver L' :=
  Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono h))

theorem value_eq_value_comap {C C₁ : Cv K Ω} (j : C.F →ₐ[Ω] C₁.F) (V : C.CurvePlace₂) (W : C₁.CurvePlace₂)
    (hVW : V.1 = W.1.comap (j : C.F →+* C₁.F)) (f : C.F) : C.vl V f = C₁.vl W (j f) := by
  have hlt : ∀ x : C.F, V.1.valuation x < 1 ↔ W.1.valuation (j x) < 1 := by
    intro x
    rw [lt_one_iff, lt_one_iff, hVW, ValuationSubring.mem_comap]
    simp only [RingHom.coe_coe, map_inv₀, map_eq_zero]
  have hu : ∀ a a' : Ω, W.1.valuation (j f - algebraMap Ω C₁.F a) < 1 →
      W.1.valuation (j f - algebraMap Ω C₁.F a') < 1 → a = a' := by
    intro a a' h h'
    by_contra hne
    have h2 := lt_of_le_of_lt (W.1.valuation.map_sub _ _) (max_lt h h')
    rw [show (j f - algebraMap Ω C₁.F a) - (j f - algebraMap Ω C₁.F a') =
      algebraMap Ω C₁.F (a' - a) by rw [map_sub]; ring] at h2
    rcases (lt_one_iff _ _).1 h2 with h3 | h3
    · exact hne (sub_eq_zero.1 ((map_eq_zero (algebraMap Ω C₁.F)).1 h3)).symm
    · exact h3 (by rw [← map_inv₀]; exact W.2.1 _)
  have hex : (∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1) ↔
      ∃ a : Ω, W.1.valuation (j f - algebraMap Ω C₁.F a) < 1 := by
    constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩
    · have := (hlt _).1 ha; rwa [map_sub, AlgHom.commutes] at this
    · apply (hlt _).2; rwa [map_sub, AlgHom.commutes]
  unfold Cv.vl
  by_cases h : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1
  · have h' := hex.1 h
    rw [dif_pos h, dif_pos h']
    apply hu
    · have := (hlt _).1 (Classical.choose_spec h); rwa [map_sub, AlgHom.commutes] at this
    · exact Classical.choose_spec h'
  · have h' : ¬ ∃ a : Ω, W.1.valuation (j f - algebraMap Ω C₁.F a) < 1 := fun h' => h (hex.2 h')
    rw [dif_neg h, dif_neg h']

theorem pointField_le_of_comap {C C₁ : Cv K Ω} (j : C.F →ₐ[Ω] C₁.F)
    (hFL : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), j f ∈ C₁.FunctionSubfieldOver (k0 K k Ω)) (V : C.CurvePlace₂) (W : C₁.CurvePlace₂)
    (hVW : V.1 = W.1.comap (j : C.F →+* C₁.F)) : C.ptF (k0 K k Ω) V ≤ C₁.ptF (k0 K k Ω) W := by
  unfold Cv.ptF
  rw [IntermediateField.adjoin_le_iff]
  rintro x (hx | ⟨f, hf, hfV, rfl⟩)
  · exact IntermediateField.subset_adjoin _ _ (Or.inl hx)
  · refine IntermediateField.subset_adjoin _ _ (Or.inr ⟨j f, hFL f hf, ?_, value_eq_value_comap j V W hVW f⟩)
    have : f ∈ W.1.comap (j : C.F →+* C₁.F) := hVW ▸ hfV
    exact ValuationSubring.mem_comap.1 this

end PadicSections.G.UnderlyingPlaceValue
