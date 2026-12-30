import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.RegularFunctionsFirstOrder
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ThetaVarieties.SpecializationComposition PadicSections.G.ThetaVarieties.GenericPairOverField

theorem rp_eq_of_ct {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (P₂ V : C.CurvePlace₂) (hG : C.IsGenericPointOver (k0 K k Ω) P₂) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (hR : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp) (hct : PlaceSpecializesTo C (k0 K k Ω) s P₂ V) : rp P₂ = V := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hcj : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hC.1).2.1 W
  obtain ⟨-, -, -, h4, -, h6, -, h8, -⟩ := hR
  set y := rp P₂
  symm
  refine (gn_holds₃ p K k Ω hp hU C hC).2.1 V y fun f hf hfy => ?_
  have hfF : f ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl hf)
  obtain ⟨hfu, hrd⟩ := h4 f hfF
  have ty : s.SpecializesTo₂ (C.vl P₂ f) (C.vl y f) := by
    have := (h8 ⟨f, hfu⟩ y fun x hx => (h6 x f hfF (by rw [hx]; exact hfy)).1).2 P₂ rfl
    rwa [show rd ⟨f, hfu⟩ = f from hrd] at this
  have hfV : f ∈ V.1 := by
    by_contra hfV
    have hi : f⁻¹ ∈ V.1 := (V.1.mem_or_inv_mem f).resolve_left hfV
    have hlt : V.1.valuation f⁻¹ < 1 := by
      have h1 : 1 < V.1.valuation f := by rw [← not_le, V.1.valuation_le_one_iff]; exact hfV
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
    have t0 := hct f⁻¹ (inv_mem hfF) hi
    rw [ExactOrderQuotient.placeValue_eq_zero_of_valuation_lt_one V hlt] at t0
    have hf0 : f ≠ 0 := by rintro rfl; exact hfV V.1.zero_mem
    have hv0 : C.vl P₂ f ≠ 0 := by
      intro h0; apply hf0
      refine eq_of_value_eq_at_generic_point C hcj hun _ P₂ hG hfF (zero_mem _) ?_
      rw [h0]; simpa using (value_algebraMap₂ C P₂ 0).symm
    rw [(value_inv_of_ne_zero C hcj hun P₂ (mem_place_of_genericPoint C _ P₂ hG f hfF) hv0).2] at t0
    have := to_mul s ty t0
    rw [mul_inv_cancel₀ hv0, mul_zero] at this
    exact one_ne_zero (to_unique s this (ImplicitDifferentiationAtPlace.to_one s)).symm
  exact ⟨hfV, to_unique s (hct f hfF hfV) ty⟩

theorem div_difference_mem_valuationRing (hLD : PlaceDivisorFirstStatement) (hRc2 : CurvePairSecondProperty) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {T : ThetaVarietyData K Ω} {C : Cv K Ω} (S : Sf T C C) (hS : S.IsAdmissible₂ k p) (x : S.X) (x₀ : T.M) (s₁ : Sp Ω)
    (hD : S.Dvx (k0 K k Ω) x s₁ x₀) (V : C.CurvePlace₂) (hV : C.IsRationalPointOver (k0 K k Ω) V) (τ : C.F) (hE : IsEtaleParameter C (k0 K k Ω) V τ)
    (φ₀ : Ω) (hφ₀ : φ₀ ∈ S.E₀ (k0 K k Ω))
    (hreg : ∀ r : Sp Ω, r.IsSpecializationOver (k0 K k Ω) ∧ PlaceSpecializesTo C (k0 K k Ω) r S.P₁ V ∧ PlaceSpecializesTo C (k0 K k Ω) r S.P₂ V → φ₀ ∈ r.w)
    (hz : s₁.SpecializesTo₂ φ₀ 0) :
    ∀ r : Sp Ω, r.IsSpecializationOver (k0 K k Ω) ∧ PlaceSpecializesTo C (k0 K k Ω) r S.P₁ V ∧ PlaceSpecializesTo C (k0 K k Ω) r S.P₂ V → φ₀ / S.δ τ ∈ r.w := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hC0 : C.IsCurveModel := hS.1
  have hcj : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC0
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hC0.1).2.1 W
  have hG2 := hS.2.2.2.2.2.1
  set L := C.ptF (k0 K k Ω) S.P₂
  have hkL : k0 K k Ω ≤ L := fun c hc => IntermediateField.subset_adjoin K _ (Or.inl hc)
  have hreg1 : ∀ f ∈ C.FunctionSubfieldOver L, f ∈ S.P₁.1 := fun f hf => mem_place_of_genericPoint C L S.P₁ hG2.2 f hf
  obtain ⟨⟨F, ⟨hF, hFv⟩, -⟩, -⟩ := ((genericValuesStatement_holds p K k Ω hp hU C hC0 L).2 S.P₁).2.1 hG2.2 φ₀ (baseField_le_pointField_pointField S hφ₀)
  subst hFv
  have hτ : τ ∈ C.FunctionSubfieldOver (k0 K k Ω) := hE.1
  have hτL : τ ∈ C.FunctionSubfieldOver L := functionsOver_mono₃ C hkL hτ
  have hF2 : F ∈ S.P₂.1 := by
    by_contra hF2
    have hFi : F⁻¹ ∈ S.P₂.1 := (S.P₂.1.mem_or_inv_mem F).resolve_left hF2
    have hlt : S.P₂.1.valuation F⁻¹ < 1 := by
      have h1 : 1 < S.P₂.1.valuation F := by rw [← not_le, S.P₂.1.valuation_le_one_iff]; exact hF2
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
    have t0 := to_vl_of_mem_FL_ptF hLD hp hU C hC0 S.P₁ S.P₂ s₁ hD.1 hD.2.2.1 hG2.2 F⁻¹ (inv_mem hF) hFi
    rw [ExactOrderQuotient.placeValue_eq_zero_of_valuation_lt_one S.P₂ hlt] at t0
    have hF0 : F ≠ 0 := by rintro rfl; exact hF2 S.P₂.1.zero_mem
    have hv0 : C.vl S.P₁ F ≠ 0 := by
      intro h0; apply hF0
      refine eq_of_value_eq_at_generic_point C hcj hun L S.P₁ hG2.2 hF (zero_mem _) ?_
      rw [h0]; simpa using (value_algebraMap₂ C S.P₁ 0).symm
    rw [(value_inv_of_ne_zero C hcj hun S.P₁ (hreg1 F hF) hv0).2] at t0
    have := to_mul s₁ hz t0
    rw [mul_inv_cancel₀ hv0, mul_zero] at this
    exact one_ne_zero (to_unique s₁ (ImplicitDifferentiationAtPlace.to_one s₁) this)
  have hF20 : C.vl S.P₂ F = 0 := to_unique s₁
    (to_vl_of_mem_FL_ptF hLD hp hU C hC0 S.P₁ S.P₂ s₁ hD.1 hD.2.2.1 hG2.2 F hF hF2) hz
  set c := C.vl S.P₂ τ
  have hcL : c ∈ L := value_mem_pointField_of_mem_functionsOver C _ S.P₂ τ hτ
  set Tt := τ - algebraMap Ω C.F c
  have hTF : Tt ∈ C.FunctionSubfieldOver L := sub_mem hτL (Subfield.subset_closure (Or.inr ⟨c, hcL, rfl⟩))
  set G := F / Tt
  have hGF : G ∈ C.FunctionSubfieldOver L := div_mem hF hTF
  have hτ1 : τ ∈ S.P₁.1 := hreg1 τ hτL
  have hvT : C.vl S.P₁ Tt = S.δ τ := by
    rw [show Tt = τ + -(algebraMap Ω C.F c) by ring, value_add_of_mem C hcj hun S.P₁ hτ1 (S.P₁.1.neg_mem _ (S.P₁.2.1 _)),
      value_neg_of_mem C hcj hun S.P₁ (S.P₁.2.1 _), value_algebraMap₂, ← sub_eq_add_neg]
    rfl
  have hδ0 : S.δ τ ≠ 0 := by
    intro h0
    have e := eq_of_value_eq_at_generic_point C hcj hun L S.P₁ hG2.2 hTF (zero_mem _)
      (by rw [hvT, h0]; simpa using (value_algebraMap₂ C S.P₁ 0).symm)
    have hτc : τ = algebraMap Ω C.F c := sub_eq_zero.1 e
    have hu := hE.2.2
    rw [hτc, ← map_sub] at hu
    have := PadicSections.B.Voc_unif_ne_zero V hu
    obtain ⟨h1, -⟩ := hu
    by_cases hc0 : c - C.vl V (algebraMap Ω C.F c) = 0
    · rw [hc0, map_zero, map_zero] at this; exact this rfl
    · rw [Cv.curve_valuation_algebraMap_eq_one V hc0] at h1; exact lt_irrefl _ h1
  have hvG : C.vl S.P₁ G = C.vl S.P₁ F / S.δ τ := by
    have hT0 : C.vl S.P₁ Tt ≠ 0 := by rw [hvT]; exact hδ0
    have hi := value_inv_of_ne_zero C hcj hun S.P₁ (hreg1 Tt hTF) hT0
    rw [show G = F * Tt⁻¹ from div_eq_mul_inv F Tt, value_mul_of_mem C hcj hun S.P₁ (hreg1 F hF) hi.1, hi.2, hvT,
      div_eq_mul_inv]
  rw [← hvG]
  have hRc := fun (G' : C.F) (hG' : G' ∈ C.FunctionSubfieldOver L) => (hRc2 p K k Ω hp hU C C hC0 hC0 S.P₁ V S.P₂ V hG2 hV hV G' hG').1
  refine (hRc G hGF).2 ?_
  intro s u rd rp hs hR hct
  obtain ⟨hFu, hFx⟩ := (hRc F hF).1 hreg s u rd rp hs hR hct
  obtain ⟨h1, h2, h3, h4, -, h6, -⟩ := id hR
  have hTu : Tt ∈ u := by
    obtain ⟨hτu, -⟩ := h4 τ hτ
    have hcw : c ∈ s.w := (hct τ hτ hE.2.1).1
    obtain ⟨hcu, -⟩ := h3 c hcw
    exact u.sub_mem hτu hcu
  have hrdT : rd ⟨Tt, hTu⟩ ≠ 0 := by
    obtain ⟨hτu, hrτ⟩ := h4 τ hτ
    have hcw : c ∈ s.w := (hct τ hτ hE.2.1).1
    obtain ⟨hcu, hrc⟩ := h3 c hcw
    have e : (⟨Tt, hTu⟩ : u) = ⟨τ, hτu⟩ - ⟨algebraMap Ω C.F c, hcu⟩ := rfl
    have hcv := hct τ hτ hE.2.1
    obtain ⟨hcw', hρ⟩ := hcv
    rw [e, map_sub, hrτ, hrc, show s.ρ ⟨c, hcw⟩ = C.vl V τ from hρ]
    intro h0
    have hu := hE.2.2
    rw [h0] at hu
    exact PadicSections.B.Voc_unif_ne_zero V hu (map_zero _)
  have hunit : IsUnit (⟨Tt, hTu⟩ : u) := by
    haveI := h2
    exact isUnit_of_map_unit rd _ (isUnit_iff_ne_zero.2 hrdT)
  have hTi : Tt⁻¹ ∈ u := CompositeValuationRing₂.inv_mem_of_unit u hTu hunit
  refine ⟨by show F / Tt ∈ u; rw [div_eq_mul_inv]; exact u.mul_mem _ _ hFu hTi, fun y hy => ?_⟩
  have hτy : τ ∈ y.1 := (h6 y τ hτ (by rw [hy]; exact hE.2.1)).1
  have hcr := placeDivisorNinthStatement_holds p K k Ω hp hU C hC0 s u rd rp hs hR y τ hτ (by rw [hy]; exact hE.2.1)
    (by rw [hy]; exact hE.2.2)
  by_cases hyv : C.vl y τ = c
  ·
    have hrp := rp_eq_of_ct hp hU C hC0 S.P₂ V hG2.1 s u rd rp hR hct
    have hyP : S.P₂ = y := hcr.1.2 S.P₂ (by rw [hrp, hy]) (by rw [hyv])
    subst hyP
    have hunif := hcr.1.1
    rw [hyv] at hunif
    have hFlt : S.P₂.1.valuation F < 1 := by
      have := valuation_sub_value_lt_one_of_uniformizer C hcj hun S.P₂ hF2
      rwa [hF20, map_zero, sub_zero] at this
    have hle := hunif.2 F hFlt
    have hT0 : Tt ≠ 0 := fun h0 => PadicSections.B.Voc_unif_ne_zero S.P₂ hunif (by
      have h0' : τ - algebraMap Ω C.F c = 0 := h0
      rw [h0', map_zero])
    rw [← S.P₂.1.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ hle zero_le
  ·
    have hTy : Tt ∈ y.1 := y.1.sub_mem hτy (y.2.1 _)
    have hvTy : C.vl y Tt ≠ 0 := by
      rw [show Tt = τ + -(algebraMap Ω C.F c) by ring, value_add_of_mem C hcj hun y hτy (y.1.neg_mem _ (y.2.1 _)),
        value_neg_of_mem C hcj hun y (y.2.1 _), value_algebraMap₂, ← sub_eq_add_neg]
      exact sub_ne_zero.2 hyv
    have hi := value_inv_of_ne_zero C hcj hun y hTy hvTy
    show F / Tt ∈ y.1
    rw [div_eq_mul_inv]
    exact y.1.mul_mem _ _ (hFx y hy) hi.1

end PadicSections.G
