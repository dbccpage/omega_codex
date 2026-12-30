import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalMaps.DomainValuationRingStalk
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.ClosedPointStalkDiscreteValuation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothCurves.NongenericPointClosed

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac.Model0
open CategoryTheory Limits AlgebraicGeometry IsLocalRing

theorem exists_stalk {C : Scheme.{0}} {R : CommRingCat.{0}} [IsLocalRing R] (y : Spec R ⟶ C) (p : C) (h : y (closedPoint R) = p) :
    ∃ φ : C.presheaf.stalk p ⟶ R, IsLocalHom φ.hom ∧ Spec.map φ ≫ C.fromSpecStalk p = y ∧
      (IsIso (Scheme.stalkClosedPointTo y) ↔ IsIso φ) := by
  subst h
  exact ⟨_, inferInstance, Scheme.Spec_stalkClosedPointTo_fromSpecStalk y, Iff.rfl⟩

theorem stalk_hom_inj {C : Scheme.{0}} {R : CommRingCat.{0}} {p : C} {φ ψ : C.presheaf.stalk p ⟶ R}
    (h : Spec.map φ ≫ C.fromSpecStalk p = Spec.map ψ ≫ C.fromSpecStalk p) : φ = ψ :=
  Spec.map_injective ((cancel_mono _).1 h)

theorem isIso_stalkClosedPointTo {C : Scheme.{0}} {R : CommRingCat.{0}} [IsLocalRing R] (p : C) (e : C.presheaf.stalk p ≅ R) :
    IsIso (Scheme.stalkClosedPointTo (Spec.map e.hom ≫ C.fromSpecStalk p)) := by
  obtain ⟨φ, -, h, hi⟩ := exists_stalk (Spec.map e.hom ≫ C.fromSpecStalk p) p
    ((congrArg (C.fromSpecStalk p) (Spec_closedPoint (f := e.hom))).trans Scheme.fromSpecStalk_closedPoint)
  rw [hi, stalk_hom_inj h]
  infer_instance

theorem isDominant_generic (C : Scheme.{0}) [IsIntegral C] : IsDominant (C.fromSpecStalk (genericPoint C)) :=
  ⟨(dense_iff_closure_eq.mpr (genericPoint_closure C)).mono
    (Set.singleton_subset_iff.mpr ⟨_, Scheme.fromSpecStalk_closedPoint⟩)⟩

theorem generic_comp {κ : Type} [Field κ] {C : Scheme.{0}} [IsIntegral C] (c : C ⟶ Spec (.of κ)) :
    C.fromSpecStalk (genericPoint C) ≫ c = Spec.map (CommRingCat.ofHom (AlgebraicCurve.baseToFunctionField c)) := by
  have h : c = C.toSpecΓ ≫ Spec.map c.appTop ≫ Spec.map (Scheme.ΓSpecIso (.of κ)).inv := by
    rw [← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  conv_lhs => rw [h]
  rw [Scheme.fromSpecStalk_toSpecΓ_assoc, ← Spec.map_comp, ← Spec.map_comp]
  rfl

section
variable {κ : Type} [Field κ] {C : Scheme.{0}} [IsIntegral C] (c : C ⟶ Spec (.of κ)) [SmoothOfRelativeDimension 1 c]
include c

theorem valuationRing_stalk (p : C) : ValuationRing (C.presheaf.stalk p) := by
  by_cases h : p = genericPoint C
  · subst h
    exact ValuationRing.of_field C.functionField
  · have := SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c p
      (AlgebraicCurve.isClosed_singleton_of_ne_genericPoint c p h)
    infer_instance

theorem exists_generic {F : Type} [Field F] (ξ : Spec (.of F) ⟶ C) (h : IsIso (Scheme.stalkClosedPointTo ξ)) :
    ∃ e : C.functionField ≅ .of F, Spec.map e.hom ≫ C.fromSpecStalk (genericPoint C) = ξ := by
  have hp : ξ (closedPoint F) = genericPoint C := by
    by_contra hn
    have := SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c _
      (AlgebraicCurve.isClosed_singleton_of_ne_genericPoint c _ hn)
    exact IsDiscreteValuationRing.not_isField _
      ((asIso (Scheme.stalkClosedPointTo ξ)).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField F))
  obtain ⟨φ, -, h1, h2⟩ := exists_stalk ξ _ hp
  have := h2.1 h
  exact ⟨asIso φ, h1⟩

theorem exists_extend {R : CommRingCat.{0}} {X : Scheme.{0}} (sC : C ⟶ Spec R) (sX : X ⟶ Spec R) [IsProper sX]
    (g : Spec C.functionField ⟶ X) (hg : g ≫ sX = C.fromSpecStalk _ ≫ sC) :
    ∃ f : C ⟶ X, C.fromSpecStalk _ ≫ f = g ∧ f ≫ sX = sC := by
  have : X.IsSeparated := ⟨by
    rw [← terminal.comp_from sX]
    infer_instance⟩
  have hE : ValuativeCriterion.Existence sX := by
    have : UniversallyClosed sX ∧ QuasiCompact sX := ⟨inferInstance, inferInstance⟩
    have h := this.1
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  let r := Scheme.RationalMap.ofFunctionField sC sX g hg
  let P := r.toPartialMap
  have hP : P.fromFunctionField = g := by
    rw [← Scheme.RationalMap.fromFunctionField_toRationalMap, Scheme.RationalMap.toRationalMap_toPartialMap]
    exact Scheme.RationalMap.fromFunctionField_ofFunctionField _ _ _ _
  have hd : ∀ p : C, p ∈ P.domain := fun p =>
    Scheme.PartialMap.mem_domain_toRationalMap_of_valuationRing_stalk sC sX hE _
      (Scheme.PartialMap.ofFromSpecStalk_comp sC sX g hg) p (valuationRing_stalk c p)
  let l := IsOpenImmersion.lift P.domain.ι (𝟙 C) (by
    intro p _
    rw [Scheme.Opens.range_ι]
    exact hd p)
  have hl : l ≫ P.domain.ι = 𝟙 C := IsOpenImmersion.lift_fac _ _ _
  have h1 : C.fromSpecStalk _ ≫ l ≫ P.hom = g := by
    rw [← hP, ← Category.assoc]
    change _ = P.domain.fromSpecStalkOfMem (genericPoint C) _ ≫ P.hom
    congr 1
    rw [← cancel_mono P.domain.ι, Category.assoc, hl, Scheme.Opens.fromSpecStalkOfMem_ι, Category.comp_id]
  refine ⟨l ≫ P.hom, h1, ?_⟩
  have := isDominant_generic C
  refine ext_of_isDominant (C.fromSpecStalk (genericPoint C)) ?_
  rw [← Category.assoc, h1, hg]

theorem mem_iff_stalk {F : Type} [Field F] (e : C.functionField ≅ .of F) (V : ValuationSubring F) (z : Spec (.of V) ⟶ C)
    (hz : Spec.map (CommRingCat.ofHom V.subtype) ≫ z = Spec.map e.hom ≫ C.fromSpecStalk (genericPoint C))
    (p : C) (hp : IsClosed ({p} : Set C)) (q : Spec (.of V)) (hq : z q = p) (f : F) :
    f ∈ V ↔ ∃ a : C.presheaf.stalk p, e.hom.hom (algebraMap _ C.functionField a) = f := by
  have h0 : z (closedPoint V) = p := by
    have : p ⤳ z (closedPoint V) := hq ▸ (specializes_closedPoint q).map z.continuous
    exact this.mem_closed hp rfl
  obtain ⟨φ, hl, h1, -⟩ := exists_stalk (R := .of V) z p h0
  have h2 : φ ≫ CommRingCat.ofHom V.subtype = C.presheaf.stalkSpecializes (genericPoint_specializes p) ≫ e.hom := by
    apply stalk_hom_inj
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, h1, hz, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have h3 : ∀ a, e.hom.hom (algebraMap _ C.functionField a) = (φ.hom a : V) := fun a => (congr(($h2).hom a)).symm
  simp only [h3]
  refine ⟨fun hf => ?_, fun ⟨a, ha⟩ => ha ▸ (φ.hom a : V).2⟩
  have := valuationRing_stalk c p
  have he : e.hom.hom (e.inv.hom f) = f := congr(($e.inv_hom_id).hom f)
  rcases ValuationRing.isInteger_or_isInteger (C.presheaf.stalk p) (K := C.functionField) (e.inv.hom f) with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact ⟨a, by rw [← h3, ha, he]⟩
  · by_cases hf0 : f = 0
    · exact ⟨0, by simp [hf0]⟩
    have h4 : ((φ.hom a : V) : F) = f⁻¹ := by
      rw [← h3, ha, ← he]
      exact (map_inv₀ (e.hom.hom : C.functionField →+* F) _).trans (by rw [he, he])
    have h5 : (φ.hom a : V) * ⟨f, hf⟩ = 1 := Subtype.ext (by
      change ((φ.hom a : V) : F) * f = 1
      rw [h4, inv_mul_cancel₀ hf0])
    obtain ⟨b, hb⟩ := (hl.map_nonunit a (IsUnit.of_mul_eq_one _ h5)).exists_left_inv
    refine ⟨b, ?_⟩
    have h6 : (φ.hom b : V) = ⟨f, hf⟩ := by
      rw [← mul_one (φ.hom b), ← h5, ← mul_assoc, ← map_mul, hb, map_one, one_mul]
    rw [h6]

theorem exists_valuationSubring {F : Type} [Field F] (e : C.functionField ≅ .of F) (p : C) (hp : IsClosed ({p} : Set C)) :
    ∃ (V : ValuationSubring F) (i : C.presheaf.stalk p ≅ .of V), V ≠ ⊤ ∧
      i.hom ≫ CommRingCat.ofHom V.subtype = C.presheaf.stalkSpecializes (genericPoint_specializes p) ≫ e.hom := by
  have := SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c p hp
  let E : C.functionField ≃+* F := e.commRingCatIsoToRingEquiv
  let ψ : C.presheaf.stalk p →+* F := E.toRingHom.comp (algebraMap _ C.functionField)
  have hψ : Function.Injective ψ := E.injective.comp (IsFractionRing.injective _ _)
  let V : ValuationSubring F := ⟨ψ.range, fun f => by
    rcases ValuationRing.isInteger_or_isInteger (C.presheaf.stalk p) (K := C.functionField) (E.symm f) with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact .inl ⟨a, (congrArg E ha).trans (E.apply_symm_apply f)⟩
    · exact .inr ⟨a, (congrArg E ha).trans ((map_inv₀ E _).trans (by rw [E.apply_symm_apply]))⟩⟩
  let i : C.presheaf.stalk p ≃+* V := RingEquiv.ofBijective ψ.rangeRestrict
    ⟨fun a b h => hψ (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
  refine ⟨V, i.toCommRingCatIso, fun h => ?_, rfl⟩
  have hs : Function.Surjective ψ := fun f => by
    have : f ∈ V := h ▸ ValuationSubring.mem_top f
    exact this
  exact IsDiscreteValuationRing.not_isField _ ((RingEquiv.ofBijective ψ ⟨hψ, hs⟩).toMulEquiv.isField (Field.toIsField F))
end

theorem exists_transcendental {κ F : Type} [Field κ] [Field F] [Algebra κ F] (h : (⊤ : IntermediateField κ F).FG) (h1 : Algebra.trdeg κ F = 1) :
    ∃ x : F, Transcendental κ x ∧ FiniteDimensional (IntermediateField.adjoin κ ({x} : Set F)) F := by
  obtain ⟨x, hx⟩ := (trdeg_ne_zero_iff.1 (h1 ▸ one_ne_zero) : Algebra.Transcendental κ F).transcendental
  refine ⟨x, hx, ?_⟩
  have := IntermediateField.fg_top_iff.1 h
  have := Algebra.EssFiniteType.of_comp κ (IntermediateField.adjoin κ ({x} : Set F)) F
  have hb := (algebraicIndependent_unique_type_iff (R := κ) (x := fun _ : Unit => x)).2 hx
    |>.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [h1])
  have ha := hb.isAlgebraic
  rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top] at ha
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem trdeg_eq_one {κ F : Type} [Field κ] [Field F] [Algebra κ F] (x : F) (hx : Transcendental κ x)
    (h : FiniteDimensional (IntermediateField.adjoin κ ({x} : Set F)) F) : Algebra.trdeg κ F = 1 := by
  have ha : Algebra.IsAlgebraic (IntermediateField.adjoin κ ({x} : Set F)) F := inferInstance
  rw [IntermediateField.isAlgebraic_adjoin_iff_top] at ha
  refine le_antisymm ((Algebra.IsAlgebraic.trdeg_le_cardinalMk κ {x}).trans (by simp)) ?_
  exact Cardinal.one_le_iff_ne_zero.2 (trdeg_ne_zero_iff.2 ⟨x, hx⟩)

end SectionsAndComplements.Jac.Model0
