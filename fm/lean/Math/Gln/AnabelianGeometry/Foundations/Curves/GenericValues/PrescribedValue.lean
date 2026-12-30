import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.ConstantField
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.AlgebraicDependence
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.InfinityExistence

noncomputable section

open Classical Polynomial

namespace PadicSections.G.ThetaVarieties

theorem isAlgebraic_of_isAlgebraic_adjoin_singleton {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω}
    {b : Ω} (hb : IsAlgebraic L b) {x : Ω} (hx : IsAlgebraic (IntermediateField.adjoin L {b}) x) :
    IsAlgebraic L x := by
  have := IntermediateField.isAlgebraic_adjoin_simple hb.isIntegral
  exact hx.restrictScalars L

theorem exists_transcendental_of_trdeg_lt_aleph0 (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (L : IntermediateField K Ω)
    (hL : Algebra.trdeg K L < Cardinal.aleph0) : ∃ b : Ω, Transcendental L b := by
  by_contra hcon
  have : Algebra.IsAlgebraic L Ω := ⟨fun b => not_not.1 fun h => hcon ⟨b, h⟩⟩
  have h1 := trdeg_add_eq K L (A := Ω)
  rw [trdeg_eq_zero (R := L) (A := Ω), add_zero] at h1
  have h2 := trdeg_add_eq K k (A := Ω)
  have h3 : Algebra.trdeg k Ω ≤ Algebra.trdeg K Ω := by
    rw [← h2]
    exact le_add_self
  have h4 := hU.2.2.2
  have h5 : Cardinal.aleph0 < Cardinal.aleph0 := by
    calc Cardinal.aleph0 ≤ Algebra.trdeg k Ω := h4
      _ ≤ Algebra.trdeg K Ω := h3
      _ = Algebra.trdeg K L := h1.symm
      _ < Cardinal.aleph0 := hL
  exact lt_irrefl _ h5

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem aeval_mem_functionSubfieldOver (L : IntermediateField K Ω) {p : Polynomial Ω} (hp : ∀ j, p.coeff j ∈ L)
    {f : C.F} (hf : f ∈ C.FunctionSubfieldOver L) : aeval f p ∈ C.FunctionSubfieldOver L := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (C.const_mem_functionSubfieldOver L (hp i)) (pow_mem hf i)

theorem placeValue_mem_of_isAlgebraic_of_generic_place (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (L : IntermediateField K Ω)
    (hLD : ∀ (π : Ω →ₗ[L] L) (n : ℕ) (a : Fin n → Ω) (x : Fin n → C.F),
      (∀ i, x i ∈ C.FunctionSubfieldOver L) → ∑ i, a i • x i = 0 → ∑ i, ((π (a i) : L) : Ω) • x i = 0)
    (V : C.CurvePlace₂) (hG : C.IsGenericPointOver L V) {f : C.F} (hf : f ∈ C.FunctionSubfieldOver L) (ha : IsAlgebraic L (C.vl V f)) :
    C.vl V f ∈ L := by
  obtain ⟨p, hp0, hpa⟩ := ha
  set q := p.map (algebraMap L Ω) with hq
  have hqL : ∀ j, q.coeff j ∈ L := fun j => by
    rw [hq, Polynomial.coeff_map]
    exact (p.coeff j).2
  have hq0 : q ≠ 0 := Polynomial.map_ne_zero hp0
  have hsub := (C.generic_place_iff_forall_mem hF hΩ L V).1 hG
  have hgL := C.aeval_mem_functionSubfieldOver L hqL hf
  have hval : C.vl V (aeval f q) = 0 := by
    rw [(C.placeValue_aeval hF hΩ V (hsub f hf) q).2, hq, Polynomial.aeval_map_algebraMap, hpa]
  have h0 : aeval f q = 0 :=
    C.eq_of_placeValue_eq_of_generic_place hF hΩ L V hG hgL (zero_mem _) (by rw [hval, C.placeValue_zero hF hΩ V])
  obtain ⟨b, hb⟩ := hF.2.2 f ⟨q, hq0, h0⟩
  have hfb : C.vl V f = b := by rw [← hb, C.placeValue_algebraMap₂ hF hΩ V]
  rw [hfb]
  exact C.mem_of_algebraMap_mem_functionSubfieldOver L hLD (by rw [hb]; exact hf)

theorem exists_placeValue_eq_of_mem_pointField (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (L : IntermediateField K Ω)
    (V : C.CurvePlace₂) (hG : C.IsGenericPointOver L V) {a : Ω} (ha : a ∈ C.ptF L V) : ∃ f ∈ C.FunctionSubfieldOver L, C.vl V f = a := by
  have hsub := (C.generic_place_iff_forall_mem hF hΩ L V).1 hG
  let S : IntermediateField K Ω :=
    { carrier := {a | ∃ f ∈ C.FunctionSubfieldOver L, C.vl V f = a}
      mul_mem' := by
        rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        exact ⟨f * g, mul_mem hf hg, C.placeValue_mul₃ hF hΩ V (hsub f hf) (hsub g hg)⟩
      one_mem' := ⟨1, one_mem _, C.placeValue_one_eq_one hF hΩ V⟩
      add_mem' := by
        rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        exact ⟨f + g, add_mem hf hg, C.placeValue_add₂ hF hΩ V (hsub f hf) (hsub g hg)⟩
      zero_mem' := ⟨0, zero_mem _, C.placeValue_zero hF hΩ V⟩
      algebraMap_mem' := fun r =>
        ⟨algebraMap Ω C.F (algebraMap K Ω r), C.const_mem_functionSubfieldOver L (L.algebraMap_mem r),
          C.placeValue_algebraMap₂ hF hΩ V _⟩
      inv_mem' := by
        rintro _ ⟨f, hf, rfl⟩
        by_cases h0 : C.vl V f = 0
        · exact ⟨0, zero_mem _, by rw [h0, inv_zero, C.placeValue_zero hF hΩ V]⟩
        · exact ⟨f⁻¹, inv_mem hf, (C.inv_mem_and_placeValue_inv_of_ne_zero hF hΩ V (hsub f hf) h0).2⟩ }
  have hle : C.ptF L V ≤ S := by
    unfold Cv.ptF
    rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, _, rfl⟩)
    · exact ⟨algebraMap Ω C.F x, C.const_mem_functionSubfieldOver L hx, C.placeValue_algebraMap₂ hF hΩ V x⟩
    · exact ⟨f, hf, rfl⟩
  exact hle ha

theorem isAlgebraic_of_mem_pointField (L : IntermediateField K Ω) (V : C.CurvePlace₂) (M : IntermediateField L Ω)
    (hLM : ∀ c ∈ L, c ∈ M) (hval : ∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 → IsAlgebraic M (C.vl V f)) :
    ∀ a ∈ C.ptF L V, IsAlgebraic M a := by
  let A := algebraicClosure M Ω
  let S : IntermediateField K Ω :=
    { carrier := {a | a ∈ A}
      mul_mem' := fun ha hb => A.mul_mem ha hb
      one_mem' := A.one_mem
      add_mem' := fun ha hb => A.add_mem ha hb
      zero_mem' := A.zero_mem
      algebraMap_mem' := fun r => A.algebraMap_mem ⟨_, hLM _ (L.algebraMap_mem r)⟩
      inv_mem' := fun x hx => A.inv_mem hx }
  have hle : C.ptF L V ≤ S := by
    unfold Cv.ptF
    rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, hfV, rfl⟩)
    · exact A.algebraMap_mem ⟨x, hLM x hx⟩
    · exact mem_algebraicClosure_iff.2 (hval f hf hfV)
  intro a ha
  exact mem_algebraicClosure_iff.1 (hle ha)

theorem exists_nonconstant_of_Md0 (hmd : C.IsCurveModel) : ∃ t ∈ C.F₀, t ∉ Set.range (algebraMap Ω C.F) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hF, -, -, -, hFL, -⟩ := hmd
  obtain ⟨x, hx, -⟩ := hF.2.1
  have hle : C.FunctionSubfieldOver ⊤ ≤ (algebraMap Ω C.F).fieldRange := by
    refine Subfield.closure_le.2 ?_
    rintro y (hy | ⟨c, -, rfl⟩)
    · obtain ⟨c, hc⟩ := hcon y hy
      exact RingHom.mem_fieldRange.2 ⟨c, hc⟩
    · exact RingHom.mem_fieldRange.2 ⟨c, rfl⟩
  rw [hFL] at hle
  obtain ⟨c, hc⟩ := RingHom.mem_fieldRange.1 (hle (Subfield.mem_top x))
  exact hx (hc ▸ isAlgebraic_algebraMap c)

theorem exists_place_placeValue_eq (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) {t : C.F}
    (htc : t ∉ Set.range (algebraMap Ω C.F)) (b : Ω) : ∃ V : C.CurvePlace₂, t ∈ V.1 ∧ C.vl V t = b := by
  set u := t - algebraMap Ω C.F b with hu'
  have hu : u ∉ Set.range (algebraMap Ω C.F) := by
    rintro ⟨d, hd⟩
    exact htc ⟨d + b, by rw [map_add, hd, hu']; ring⟩
  have hu0 : u ≠ 0 := fun h => hu ⟨0, by rw [map_zero, h]⟩
  have hui : u⁻¹ ∉ Set.range (algebraMap Ω C.F) := by
    rintro ⟨d, hd⟩
    exact hu ⟨d⁻¹, by rw [map_inv₀, hd, inv_inv]⟩
  obtain ⟨V, hV⟩ := PadicSections.G.exists_place_notMem_of_transcendental u⁻¹ (PadicSections.G.CurveTranscendenceDegree.transc hF hui)
  obtain ⟨h1, h2⟩ := C.inv_mem_and_placeValue_inv_eq_zero_of_notMem hF hΩ V hV
  rw [inv_inv] at h1 h2
  have ht : t = u + algebraMap Ω C.F b := by rw [hu']; ring
  refine ⟨V, ?_, ?_⟩
  · rw [ht]
    exact V.1.add_mem _ _ h1 (C.const_mem_place V b)
  · rw [ht, C.placeValue_add₂ hF hΩ V h1 (C.const_mem_place V b), h2, C.placeValue_algebraMap₂ hF hΩ V,
      zero_add]

end Cv

end PadicSections.G.ThetaVarieties
