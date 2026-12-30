import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Defs
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.SmoothIntegralCurves
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.CurveModel.ExistenceOverPerfectField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothCurves.FunctionFieldFinitelyGenerated
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothCurves.FunctionFieldIsCurve
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.SeparatingTranscendental

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open CategoryTheory AlgebraicGeometry IsLocalRing MainClauses.AbelianCuspForms ProPGrothendieck.FW

namespace Model0
variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem value_comp {X Y : Scheme.{0}} {x : Spec (.of F) ⟶ X} {V : Pl κ F} {y : Spec (.of κ) ⟶ X} (h : Value x V y) (f : X ⟶ Y) :
    Value (x ≫ f) V (y ≫ f) := by
  obtain ⟨z, ev, h1, rfl, rfl⟩ := h
  exact ⟨z ≫ f, ev, h1, (Category.assoc ..).symm, (Category.assoc ..).symm⟩

theorem point_w {C : Over (Spec (.of κ))} (y : specOver κ κ ⟶ C) : y.left ≫ C.hom = 𝟙 (Spec (.of κ)) :=
  (Over.w y).trans (Spec.map_id _)

theorem exists_isModel (C : Over (Spec (.of κ))) [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left]
    (φ : F ≃+* C.left.functionField) (hφ : ∀ a, φ (algebraMap κ F a) = AlgebraicCurve.baseToFunctionField C.hom a) :
    ∃ ξ : specOver κ F ⟶ C, IsModel C ξ := by
  let e : C.left.functionField ≅ .of F := φ.symm.toCommRingCatIso
  refine ⟨Over.homMk (Spec.map e.hom ≫ C.left.fromSpecStalk _) ?_, ‹_›, ‹_›, ‹_›, isIso_stalkClosedPointTo _ e⟩
  refine (Category.assoc ..).trans ?_
  rw [generic_comp]
  refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
  ext a
  exact φ.symm_apply_eq.2 (hφ a).symm

variable {C : Over (Spec (.of κ))} {ξ : specOver κ F ⟶ C}

theorem isModel_dominant (h : IsModel C ξ) : IsDominant ξ.left := by
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨e, he⟩ := exists_generic C.hom ξ.left h
  have := isDominant_generic C.left
  rw [← he]
  exact inferInstanceAs (IsDominant (Spec.map e.hom ≫ C.left.fromSpecStalk _))

theorem isModel_extend (h : IsModel C ξ) {R : CommRingCat.{0}} {X : Scheme.{0}} (sC : C.left ⟶ Spec R) (sX : X ⟶ Spec R) [IsProper sX]
    (x : Spec (.of F) ⟶ X) (hx : x ≫ sX = ξ.left ≫ sC) : ∃ f : C.left ⟶ X, ξ.left ≫ f = x ∧ f ≫ sX = sC := by
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨e, he⟩ := exists_generic C.hom ξ.left h
  rw [← he] at hx ⊢
  obtain ⟨f, h1, h2⟩ := exists_extend C.hom sC sX (Spec.map e.inv ≫ x) (by
    rw [Category.assoc, hx]
    change Spec.map e.inv ≫ (Spec.map e.hom ≫ _) ≫ _ = _
    rw [Category.assoc, ← Spec.map_comp_assoc, e.hom_inv_id, Spec.map_id, Category.id_comp])
  refine ⟨f, ?_, h2⟩
  change (Spec.map e.hom ≫ _) ≫ f = x
  rw [Category.assoc, h1, ← Spec.map_comp_assoc, e.inv_hom_id, Spec.map_id, Category.id_comp]

variable [IsAlgClosed κ]

theorem isModel_place (h : IsModel C ξ) (y : specOver κ κ ⟶ C) : ∃! V : Pl κ F, Value ξ.left V y.left := by
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨e, he⟩ := exists_generic C.hom ξ.left h
  have hy := point_w y
  have hξ : (Spec.map e.hom ≫ C.left.fromSpecStalk _) ≫ C.hom = spec (algebraMap κ F) := he ▸ Over.w ξ
  rw [← he]
  generalize y.left = y at hy
  change Spec (.of κ) ⟶ C.left at y
  have hp : IsClosed ({y (closedPoint κ)} : Set C.left) := (pointEquivClosedPoint C.hom ⟨y, hy⟩).2
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨V, i, hV, hi⟩ := exists_valuationSubring C.hom e _ hp
    obtain ⟨φ, -, hφ, -⟩ := exists_stalk (R := .of κ) y _ rfl
    obtain ⟨k, hk⟩ := Spec.map_surjective (C.left.fromSpecStalk (y (closedPoint κ)) ≫ C.hom)
    have h1 : k ≫ i.hom ≫ CommRingCat.ofHom V.subtype = CommRingCat.ofHom (algebraMap κ F) := by
      apply Spec.map_injective
      rw [hi, Spec.map_comp, hk, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc,
        ← Category.assoc, hξ]
    have h2 : k ≫ φ = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, hk, ← Category.assoc, Spec.map_id]
      exact (congrArg (· ≫ C.hom) hφ).trans hy
    have h3 : ∀ a : κ, ((i.hom.hom (k.hom a) : V) : F) = algebraMap κ F a := fun a => congr(($h1).hom a)
    refine ⟨⟨V, fun a => h3 a ▸ (i.hom.hom (k.hom a) : V).2, hV⟩, Spec.map i.hom ≫ C.left.fromSpecStalk _, (i.inv ≫ φ).hom, fun a => ?_, ?_, ?_⟩
    · refine (congrArg (i.inv ≫ φ).hom (Subtype.ext (h3 a)).symm).trans ?_
      change (k ≫ i.hom ≫ i.inv ≫ φ).hom a = a
      rw [i.hom_inv_id_assoc, h2]
      rfl
    · change Spec.map (CommRingCat.ofHom V.subtype) ≫ _ = _
      rw [← Spec.map_comp_assoc, hi, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    · change Spec.map (i.inv ≫ φ) ≫ _ = _
      rw [← Spec.map_comp_assoc, i.hom_inv_id_assoc]
      exact hφ
  · rintro V W ⟨z, ev, -, h1, h2⟩ ⟨z', ev', -, h1', h2'⟩
    refine Subtype.ext (SetLike.ext fun f => ?_)
    rw [mem_iff_stalk C.hom e V.1 z h1 _ hp (spec ev (closedPoint κ)) (by rw [← h2]; rfl),
      mem_iff_stalk C.hom e W.1 z' h1' _ hp (spec ev' (closedPoint κ)) (by rw [← h2']; rfl)]

theorem isModel_cases (h : IsModel C ξ) (Ω : Type) [Field Ω] [Algebra κ Ω] (y : specOver κ Ω ⟶ C) :
    (∃ c : specOver κ κ ⟶ C, y = const Ω c) ∨ ∃ e : F →ₐ[κ] Ω, y.left = spec (e : F →+* Ω) ≫ ξ.left := by
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨e, he⟩ := exists_generic C.hom ξ.left h
  let y' : Spec (.of Ω) ⟶ C.left := y.left
  have hy : y' ≫ C.hom = spec (algebraMap κ Ω) := Over.w y
  by_cases hp : y' (closedPoint Ω) = genericPoint C.left
  · obtain ⟨φ, -, hφ, -⟩ := exists_stalk (R := .of Ω) y' _ hp
    have hξ : (Spec.map e.hom ≫ C.left.fromSpecStalk _) ≫ C.hom = spec (algebraMap κ F) := he ▸ Over.w ξ
    have h0 : Spec.map (e.inv ≫ φ) ≫ Spec.map e.hom ≫ C.left.fromSpecStalk _ = y' := by
      rw [← Spec.map_comp_assoc, e.hom_inv_id_assoc, hφ]
    have h1 : CommRingCat.ofHom (algebraMap κ F) ≫ e.inv ≫ φ = CommRingCat.ofHom (algebraMap κ Ω) := by
      apply Spec.map_injective
      rw [Spec.map_comp]
      refine (congrArg (_ ≫ ·) hξ.symm).trans ?_
      rw [← Category.assoc, h0, hy]
    refine .inr ⟨⟨(e.inv ≫ φ).hom, fun a => congr(($h1).hom a)⟩, ?_⟩
    rw [← he]
    exact h0.symm
  · have hc := AlgebraicCurve.isClosed_singleton_of_ne_genericPoint C.hom _ hp
    let c := pointOfClosedPoint C.hom _ hc
    have hw : c ≫ C.hom = 𝟙 _ := pointOfClosedPoint_comp _ _ _
    refine .inl ⟨Over.homMk c (hw.trans (Spec.map_id _).symm), Over.OverMorphism.ext ?_⟩
    change y' = spec (algebraMap κ Ω) ≫ c
    obtain ⟨t, ht⟩ : ∃ t, t ≫ c = y' := ⟨Spec.map (C.left.descResidueField (Scheme.stalkClosedPointTo y')) ≫
        Spec.map (residueFieldIsoBase C.hom _ hc).inv, by
      refine Eq.trans ?_ (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω C.left y')
      rw [Category.assoc]
      congr 1
      change _ ≫ Spec.map (residueFieldIsoBase C.hom _ hc).hom ≫ _ = _
      rw [← Spec.map_comp_assoc, Iso.hom_inv_id, Spec.map_id, Category.id_comp]⟩
    have : t = spec (algebraMap κ Ω) := by
      rw [← hy, ← Category.comp_id t, ← hw, ← Category.assoc, ht]
    rw [← this, ht]

theorem exists_model (hF : Fn κ F) : ∃ (C : Over (Spec (.of κ))) (ξ : specOver κ F ⟶ C), IsModel C ξ := by
  obtain ⟨M⟩ := AlgebraicCurve.CurveModel.nonempty_of_perfectField κ F (exists_transcendental hF.1 hF.2)
  exact ⟨.mk M.toBase, @exists_isModel κ F _ _ _ (.mk M.toBase) M.isProper M.smooth M.isIntegral M.functionFieldEquiv M.functionFieldEquiv_algebraMap⟩
end Model0
open Model0

theorem model (hv : StValue) : StModel where
  model κ F _ _ _ _ _ hF := exists_model hF
  field κ _ _ C _ _ _ := by
    let _ := (AlgebraicCurve.baseToFunctionField C.hom).toAlgebra
    have := AlgebraicCurve.essFiniteType_functionField C.hom
    have := AlgebraicCurve.isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one (F := C.left.functionField) C.hom
      (RingEquiv.refl _) fun _ => rfl
    obtain ⟨t, h1, h2, -⟩ := AlgebraicCurve.IsCurveOver.exists_separating_transcendental (K := κ) (F := C.left.functionField)
    obtain ⟨ξ, h⟩ := exists_isModel (F := C.left.functionField) C (RingEquiv.refl _) fun _ => rfl
    exact ⟨C.left.functionField, inferInstance, _, ξ, ⟨IntermediateField.fg_top_iff.2 ‹_›, trdeg_eq_one t h1 h2⟩, h⟩
  points κ F _ _ _ _ _ hF C ξ h := by
    have := h.proper
    choose pt hpt using hv.unique κ F hF κ C ξ
    refine ⟨.ofBijective pt ⟨fun V W e => (isModel_place h (pt V)).unique ((hpt V _).2 rfl) ((hpt W _).2 (e ▸ rfl)), fun y => ?_⟩,
      fun V => (hpt V _).2 rfl⟩
    obtain ⟨V, hV⟩ := (isModel_place h y).exists
    exact ⟨V, Over.OverMorphism.ext ((hpt V _).1 hV).symm⟩
  extend κ F _ _ _ _ _ _ C X ξ _ h := by
    refine ⟨fun f g e => Over.OverMorphism.ext ?_, fun x => ?_⟩
    · have := h.integral
      have := isModel_dominant h
      exact ext_of_isDominant_of_isSeparated X.hom ((Over.w f).trans (Over.w g).symm) ξ.left (congrArg (·.left) e)
    · obtain ⟨f, h1, h2⟩ := isModel_extend h C.hom X.hom x.left ((Over.w x).trans (Over.w ξ).symm)
      exact ⟨Over.homMk f h2, Over.OverMorphism.ext h1⟩
  ext κ F _ _ _ _ _ hF K _ _ _ _ X _ x x' H := by
    obtain ⟨C, ξ, h⟩ := exists_model hF
    have := h.integral
    have := h.proper
    have hw : ξ.left ≫ C.hom ≫ spec (algebraMap K κ) = spec (algebraMap K F) := by
      rw [← Category.assoc, Over.w ξ]
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    obtain ⟨f, h1, h2⟩ := isModel_extend h (C.hom ≫ spec (algebraMap K κ)) X.hom x.left ((Over.w x).trans hw.symm)
    obtain ⟨f', h1', h2'⟩ := isModel_extend h (C.hom ≫ spec (algebraMap K κ)) X.hom x'.left ((Over.w x').trans hw.symm)
    have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
    have e : f = f' := by
      refine ext_of_fromSpecResidueField_eq f f' X.hom (closedPoints C.left) (dense_iff_closure_eq.2 closure_closedPoints)
        (fun p hp => ?_) (h2.trans h2'.symm)
      rw [← cancel_epi (Spec.map (residueFieldIsoBase C.hom p hp).hom), ← Category.assoc, ← Category.assoc]
      obtain ⟨V, hV⟩ := (isModel_place h (Over.homMk (pointOfClosedPoint C.hom p hp)
        ((pointOfClosedPoint_comp _ _ _).trans (Spec.map_id _).symm))).exists
      obtain ⟨y, hy, hy'⟩ := H V
      obtain ⟨u, hu⟩ := hv.unique κ F hF K X x V
      obtain ⟨u', hu'⟩ := hv.unique κ F hF K X x' V
      exact ((hu _).1 (h1 ▸ value_comp hV f)).trans (((hu _).1 hy).symm.trans (((hu' _).1 hy').trans ((hu' _).1 (h1' ▸ value_comp hV f')).symm))
    exact Over.OverMorphism.ext (h1.symm.trans (e ▸ h1'))
  cases κ F _ _ _ _ _ _ C ξ Ω _ _ y h := isModel_cases h Ω y

end SectionsAndComplements.Jac
