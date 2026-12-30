import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.CurveModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.TwoChartMaps.FiniteFibresToAffineLine
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.CurveStalkValuationRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.DivisorClassGroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.Repartitions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.IsCurveOver
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.AdelicIndex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.StichtenothGenusExists
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Places.DegreePositive
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothCurves.FunctionFieldIsCurve
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothCurves.FunctionFieldFinitelyGenerated
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothCurves.PlaceOfClosedPoint
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothCurves.PointDeterminedByStalk
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothCurves.NongenericPointClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.ConstantsOfRationalPlace
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AffineOpens.SectionsAsStalkIntersection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothCurves.InfinitelyManyClosedPoints
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Opens_isProper_toSpecPolynomial_of_maximal

set_option maxHeartbeats 1600000

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Opens_isProper_toSpecPolynomial_of_maximal.AlgebraicGeometry Polynomial AlgebraicGeometry.Polynomial"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp IsLocallyNoetherian IsOpenImmersion.lift Scheme.Opens.topIso_inv Scheme.Opens.toScheme_presheaf_map HasAffineProperty IsProper LocallyOfFiniteType.isLocallyNoetherian Scheme.Opens.range_ι Scheme.Hom Scheme.Hom.germ_stalkMap_apply Scheme.stalkClosedPointTo_comp IsProper.eq_valuativeCriterion Scheme.SpecMap_stalkSpecializes_fromSpecStalk IsSeparated.of_comp QuasiCompact LocallyOfFiniteType Spec IsIntegral Spec.map Scheme.toSpecΓ_naturality Scheme.ΓSpecIso_inv_naturality Scheme Spec.map_surjective Scheme.toSpecΓ_appTop Scheme.stalkClosedPointTo IsOpenImmersion Scheme.Opens.ι_app_self ValuativeCriterion.iff HasAffineProperty.iff_of_isAffine Spec.map_injective IsSeparated.valuativeCriterion locallyOfFiniteType_of_comp IsSeparated Scheme.Spec_stalkClosedPointTo_fromSpecStalk toSpecΓ_SpecMap_ΓSpecIso_inv IsProper.of_valuativeCriterion IsNoetherian Scheme.Opens ValuativeCriterion.Existence ValuativeCriterion Scheme.ΓSpecIso_naturality IsOpenImmersion.lift_fac Scheme.germ_stalkClosedPointTo toSpecΓ Scheme.ΓSpecIso"
p2m_open "AlgebraicGeometry"

variable {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))

namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Opens.topIso_inv Opens.toScheme_presheaf_map germToFunctionField fromSpecStalk Opens.range_ι Hom Γ Hom.germ_stalkMap_apply stalkClosedPointTo_comp SpecMap_stalkSpecializes_fromSpecStalk topIso toSpecΓ_naturality ΓSpecIso_inv_naturality functionField toSpecΓ_appTop stalkClosedPointTo Opens.ι_app_self Spec_stalkClosedPointTo_fromSpecStalk Opens ΓSpecIso_naturality germ_stalkClosedPointTo ΓSpecIso toSpecΓ" namespace Opens p2m_export "AlgebraicGeometry.Scheme.Opens" "topIso_inv toScheme_presheaf_map toSpecΓ range_ι toSpecΓ_naturality toSpecΓ_appTop ι_app_self topIso ι ι_preimage_self" end Scheme.Opens
p2m_open_scoped "AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Opens" in

noncomputable abbrev Scheme.Opens.baseRingHom (U : C.Opens) : k →+* Γ((U : Scheme.{u}), ⊤) :=
  (U.ι ≫ c).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

p2m_open_scoped "AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Opens" in

noncomputable abbrev Scheme.Opens.toSpecPolynomial (U : C.Opens) (s : Γ(C, U)) :
    (U : Scheme.{u}) ⟶ Spec (CommRingCat.of k[X]) :=
  (U : Scheme.{u}).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (Polynomial.eval₂RingHom (Scheme.Opens.baseRingHom c U) (U.topIso.inv s)))

p2m_open_scoped "AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Opens" in

theorem Scheme.Opens.toSpecPolynomial_comp_C (U : C.Opens) (s : Γ(C, U)) :
    Scheme.Opens.toSpecPolynomial c U s ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X])) =
      U.ι ≫ c := by
  simp only [Scheme.Opens.toSpecPolynomial, Category.assoc, ← Spec.map_comp]
  have h1 : CommRingCat.ofHom (Polynomial.C : k →+* k[X]) ≫ CommRingCat.ofHom
      (Polynomial.eval₂RingHom (Scheme.Opens.baseRingHom c U) (U.topIso.inv s)) =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (U.ι ≫ c).appTop := by
    ext a
    simp [Scheme.Opens.baseRingHom]
  refine (congrArg (fun m => (U : Scheme.{u}).toSpecΓ ≫ Spec.map m) h1).trans ?_
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

section general

open IsLocalRing

namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Opens.topIso_inv Opens.toScheme_presheaf_map germToFunctionField fromSpecStalk Opens.range_ι Hom Γ Hom.germ_stalkMap_apply stalkClosedPointTo_comp SpecMap_stalkSpecializes_fromSpecStalk topIso toSpecΓ_naturality ΓSpecIso_inv_naturality functionField toSpecΓ_appTop stalkClosedPointTo Opens.ι_app_self Spec_stalkClosedPointTo_fromSpecStalk Opens ΓSpecIso_naturality germ_stalkClosedPointTo ΓSpecIso toSpecΓ" end Scheme
p2m_open_scoped "AlgebraicGeometry.Scheme" in

theorem Scheme.comp_appTop' {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).appTop = g.appTop ≫ f.appTop := rfl

p2m_open_scoped "AlgebraicGeometry.Scheme" in

theorem Scheme.stalkClosedPointTo_germ_top {Y : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
    (f : Spec R ⟶ Y) (t : Γ(Y, ⊤)) :
    (Scheme.stalkClosedPointTo f).hom (Y.presheaf.germ ⊤ (f.base (closedPoint R)) trivial t) =
      (Scheme.ΓSpecIso R).hom (f.appTop t) := by
  rw [← CommRingCat.comp_apply, Scheme.germ_stalkClosedPointTo f ⊤ trivial]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
    CommRingCat.comp_apply, TopologicalSpace.Opens.map_top, eqToHom_refl, op_id,
    CategoryTheory.Functor.map_id, CommRingCat.id_apply]

p2m_open_scoped "AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Opens" in

theorem Scheme.Opens.ι_app_self_apply {X : Scheme.{u}} (U : X.Opens) (s : Γ(X, U)) :
    U.ι.app U s = (U : Scheme.{u}).presheaf.map (eqToHom U.ι_preimage_self).op (U.topIso.inv s) := by
  simp only [Scheme.Opens.ι_app_self, Scheme.Opens.topIso_inv, Scheme.Opens.toScheme_presheaf_map]
  erw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]
  rfl

end general

p2m_open_scoped "AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Opens" in

theorem Scheme.Opens.toSpecPolynomial_appTop_X (U : C.Opens) (s : Γ(C, U)) :
    (Scheme.Opens.toSpecPolynomial c U s).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of k[X])).inv X) = U.topIso.inv s := by
  have h := congrArg (fun φ => φ.hom X) (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (Polynomial.eval₂RingHom (Scheme.Opens.baseRingHom c U) (U.topIso.inv s))))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at h
  simp only [Scheme.Opens.toSpecPolynomial, Scheme.comp_appTop', Scheme.toSpecΓ_appTop,
    CommRingCat.comp_apply]
  erw [← h]
  exact CategoryTheory.Iso.inv_hom_id_apply (Scheme.ΓSpecIso Γ(U, ⊤)) _

p2m_open_scoped "AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Opens" in

theorem Scheme.Opens.ΓSpecIso_appTop_topIso_inv_eq (U : C.Opens) (s : Γ(C, U))
    {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {i₁ : Spec (.of K) ⟶ (U : Scheme.{u})} {i₂ : Spec (.of R) ⟶ Spec (.of k[X])}
    (w : i₁ ≫ Scheme.Opens.toSpecPolynomial c U s =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ i₂) :
    (Scheme.ΓSpecIso (.of K)).hom (i₁.appTop (U.topIso.inv s)) =
      algebraMap R K ((Scheme.ΓSpecIso (.of R)).hom
        (i₂.appTop ((Scheme.ΓSpecIso (CommRingCat.of k[X])).inv X))) := by
  have h1 : i₁.appTop ((Scheme.Opens.toSpecPolynomial c U s).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of k[X])).inv X)) =
      (Spec.map (CommRingCat.ofHom (algebraMap R K))).appTop
        (i₂.appTop ((Scheme.ΓSpecIso (CommRingCat.of k[X])).inv X)) := by
    rw [← CommRingCat.comp_apply, ← Scheme.comp_appTop', w]
    rfl
  rw [Scheme.Opens.toSpecPolynomial_appTop_X] at h1
  rw [h1, ← CommRingCat.comp_apply _ (Scheme.ΓSpecIso (.of K)).hom, Scheme.ΓSpecIso_naturality,
    CommRingCat.comp_apply]
  rfl

p2m_open_scoped "AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Opens" in
open IsLocalRing in

theorem Scheme.Opens.valuativeCriterion_existence_toSpecPolynomial
    [IsIntegral C] [IsProper c] (hval : ∀ x : C, ValuationRing (C.presheaf.stalk x))
    (U : C.Opens) [Nonempty U] (s : Γ(C, U))
    (hU : ∀ x : C, C.germToFunctionField U s ∈
      (algebraMap (C.presheaf.stalk x) C.functionField).range → x ∈ U) :
    ValuativeCriterion.Existence (Scheme.Opens.toSpecPolynomial c U s) := by
  rintro ⟨R, K, i₁, i₂, ⟨w⟩⟩
  haveI : IsDomain (CommRingCat.of R) := ‹_›
  haveI : ValuationRing (CommRingCat.of R) := ‹_›
  letI : Field (CommRingCat.of K) := ‹_›
  set φ := Scheme.Opens.toSpecPolynomial c U s with hφ
  set πC := Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X])) with hπC
  set α := Spec.map (CommRingCat.ofHom (algebraMap R K)) with hα

  have hvc : ValuativeCriterion c := by
    have h : IsProper c := inferInstance
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  have w' : (i₁ ≫ U.ι) ≫ c = α ≫ (i₂ ≫ πC) := by
    rw [Category.assoc, ← Scheme.Opens.toSpecPolynomial_comp_C c U s, ← hφ, reassoc_of% w]
  obtain ⟨ℓ, hl₁, hl₂⟩ := (hvc.existence ⟨R, K, i₁ ≫ U.ι, i₂ ≫ πC, ⟨w'⟩⟩).exists_lift
  dsimp only at hl₁ hl₂
  set x₁ := ℓ.base (closedPoint R) with hx₁
  have hp₀U : (i₁ ≫ U.ι).base (closedPoint K) ∈ U := (i₁.base (closedPoint K)).2
  have h01 : (i₁ ≫ U.ι).base (closedPoint K) ⤳ x₁ := by
    rw [← hl₁]
    exact (specializes_closedPoint _).map ℓ.continuous

  have hF1 : Scheme.stalkClosedPointTo ℓ ≫ CommRingCat.ofHom (algebraMap R K) =
      C.presheaf.stalkSpecializes h01 ≫ Scheme.stalkClosedPointTo (i₁ ≫ U.ι) := by
    apply Spec.map_injective
    rw [← cancel_mono (C.fromSpecStalk x₁), Spec.map_comp, Category.assoc,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hl₁, Spec.map_comp, Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

  set r₀ : R := (Scheme.ΓSpecIso (.of R)).hom
    (i₂.appTop ((Scheme.ΓSpecIso (CommRingCat.of k[X])).inv X)) with hr₀
  have hF3 : (Scheme.stalkClosedPointTo (i₁ ≫ U.ι)).hom (C.presheaf.germ U _ hp₀U s) =
      algebraMap R K r₀ := by
    rw [hr₀, ← Scheme.Opens.ΓSpecIso_appTop_topIso_inv_eq c U s w, Scheme.stalkClosedPointTo_comp]
    show (Scheme.stalkClosedPointTo i₁).hom ((U.ι.stalkMap (i₁.base (closedPoint K))).hom
      (C.presheaf.germ U (U.ι.base (i₁.base (closedPoint K))) hp₀U s)) = _
    rw [Scheme.Hom.germ_stalkMap_apply U.ι U (i₁.base (closedPoint K)) hp₀U s]
    rw [Scheme.Opens.ι_app_self_apply, TopCat.Presheaf.germ_res_apply,
      Scheme.stalkClosedPointTo_germ_top]

  have hx₁U : x₁ ∈ U := by
    apply hU
    haveI := hval x₁
    rcases ValuationRing.isInteger_or_isInteger (C.presheaf.stalk x₁) (C.germToFunctionField U s)
      with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ⟨a, ha⟩
    by_cases hf0 : C.germToFunctionField U s = 0
    · exact ⟨0, by rw [hf0, map_zero]⟩
    suffices hu : IsUnit a by
      obtain ⟨b, hab⟩ := hu.exists_right_inv
      refine ⟨b, ?_⟩
      have e := congrArg (algebraMap (C.presheaf.stalk x₁) C.functionField) hab
      rw [map_mul, map_one, ha] at e
      rw [← mul_inv_cancel_left₀ hf0 (algebraMap _ _ b), e, mul_one]
    apply isUnit_of_map_unit (Scheme.stalkClosedPointTo ℓ).hom a
    refine isUnit_iff_exists_inv.mpr ⟨r₀, ?_⟩
    apply IsFractionRing.injective R K
    rw [map_mul, map_one]
    have e1 : algebraMap R K ((Scheme.stalkClosedPointTo ℓ).hom a) =
        (Scheme.stalkClosedPointTo (i₁ ≫ U.ι)).hom (C.presheaf.stalkSpecializes h01 a) := by
      have := congrArg (fun g => g.hom a) hF1
      simp at this
      exact this
    have e2 : (C.presheaf.stalkSpecializes h01).hom a * C.presheaf.germ U _ hp₀U s = 1 := by
      apply IsFractionRing.injective (C.presheaf.stalk ((i₁ ≫ U.ι).base (closedPoint K)))
        C.functionField
      rw [map_mul, map_one]
      have e3 : algebraMap (C.presheaf.stalk ((i₁ ≫ U.ι).base (closedPoint K))) C.functionField
          ((C.presheaf.stalkSpecializes h01).hom a) =
          algebraMap (C.presheaf.stalk x₁) C.functionField a := by
        change (C.presheaf.stalkSpecializes h01 ≫ C.presheaf.stalkSpecializes _).hom a = _
        rw [TopCat.Presheaf.stalkSpecializes_comp]
        rfl
      have e4 : algebraMap (C.presheaf.stalk ((i₁ ≫ U.ι).base (closedPoint K))) C.functionField
          (C.presheaf.germ U _ hp₀U s) = C.germToFunctionField U s := by
        change (C.presheaf.germ U _ hp₀U ≫ C.presheaf.stalkSpecializes _).hom s = _
        rw [TopCat.Presheaf.germ_stalkSpecializes]
      rw [e3, e4, ha, inv_mul_cancel₀ hf0]
    rw [e1, ← hF3, ← map_mul, e2, map_one]

  have hrange : Set.range ℓ.base ⊆ Set.range U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact ((specializes_closedPoint y).map ℓ.continuous).mem_open U.isOpen hx₁U
  have hl : IsOpenImmersion.lift U.ι ℓ hrange ≫ U.ι = ℓ := IsOpenImmersion.lift_fac _ _ _
  have h1 : α ≫ IsOpenImmersion.lift U.ι ℓ hrange = i₁ := by
    rw [← cancel_mono U.ι, Category.assoc, hl, hl₁]
  refine ⟨⟨⟨IsOpenImmersion.lift U.ι ℓ hrange, h1, ?_⟩⟩⟩
  have key : α ≫ (IsOpenImmersion.lift U.ι ℓ hrange ≫ φ) = α ≫ i₂ := by
    rw [← Category.assoc, h1, w]
  generalize IsOpenImmersion.lift U.ι ℓ hrange ≫ φ = m at key ⊢
  obtain ⟨m, rfl⟩ := Spec.map_surjective m
  obtain ⟨n, rfl⟩ := Spec.map_surjective i₂
  rw [hα, ← Spec.map_comp, ← Spec.map_comp] at key
  have key' := Spec.map_injective key
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
  apply IsFractionRing.injective R K
  have := congrArg (fun g => g.hom p) key'
  simpa using this

p2m_open_scoped "AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Opens" in

theorem Scheme.Opens.isProper_toSpecPolynomial_of_maximal'
    [IsIntegral C] [IsProper c] (hval : ∀ x : C, ValuationRing (C.presheaf.stalk x))
    (U : C.Opens) [Nonempty U] (s : Γ(C, U))
    (hU : ∀ x : C, C.germToFunctionField U s ∈
      (algebraMap (C.presheaf.stalk x) C.functionField).range → x ∈ U) :
    IsProper (Scheme.Opens.toSpecPolynomial c U s) := by
  set φ := Scheme.Opens.toSpecPolynomial c U s with hφ
  have htri := Scheme.Opens.toSpecPolynomial_comp_C c U s

  haveI : CompactSpace C :=
    (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact) (f := c)).mp inferInstance
  haveI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  haveI : IsNoetherian C := ⟨⟩
  haveI : CompactSpace (U : Scheme.{u}) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (U : Set C))
  haveI : QuasiCompact φ := inferInstance

  haveI : LocallyOfFiniteType (φ ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X]))) := by
    rw [hφ, htri]; infer_instance
  haveI : LocallyOfFiniteType φ := locallyOfFiniteType_of_comp φ
    (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X])))
  haveI : IsSeparated (φ ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X]))) := by
    rw [hφ, htri]; infer_instance
  haveI : IsSeparated φ := IsSeparated.of_comp φ
    (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X])))
  refine IsProper.of_valuativeCriterion φ (ValuativeCriterion.iff.mpr ⟨?_, IsSeparated.valuativeCriterion φ⟩)
  exact Scheme.Opens.valuativeCriterion_existence_toSpecPolynomial c hval U s hU

end AlgebraicGeometry

theorem solution
    {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c] (hval : ∀ x : C, ValuationRing (C.presheaf.stalk x))
    (U : C.Opens) [Nonempty U] (s : Γ(C, U))
    (hU : ∀ x : C, C.germToFunctionField U s ∈
      (algebraMap (C.presheaf.stalk x) C.functionField).range → x ∈ U) :
    IsProper ((U : Scheme.{u}).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (Polynomial.eval₂RingHom ((U.ι ≫ c).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)
        (U.topIso.inv s)))) :=
  AlgebraicGeometry.Scheme.Opens.isProper_toSpecPolynomial_of_maximal' c hval U s hU
end S_AlgebraicGeometry_Scheme_Opens_isProper_toSpecPolynomial_of_maximal
end FermatProofs
end
section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

theorem AlgebraicGeometry.Scheme.Opens.isProper_toSpecPolynomial_of_maximal
    {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c] (hval : ∀ x : C, ValuationRing (C.presheaf.stalk x))
    (U : C.Opens) [Nonempty U] (s : Γ(C, U))
    (hU : ∀ x : C, C.germToFunctionField U s ∈
      (algebraMap (C.presheaf.stalk x) C.functionField).range → x ∈ U) :
    IsProper ((U : Scheme.{u}).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (Polynomial.eval₂RingHom ((U.ι ≫ c).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)
        (U.topIso.inv s)))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Opens_isProper_toSpecPolynomial_of_maximal.solution
end
section
namespace FermatProofs.S_AlgebraicCurve_isAffineOpen_of_maximal_domain

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial AlgebraicGeometry.Polynomial"

theorem solution
    {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
    (U : C.Opens) [Nonempty U] (s : Γ(C, U))
    (hU : ∀ x : C, C.germToFunctionField U s ∈
      (algebraMap (C.presheaf.stalk x) C.functionField).range → x ∈ U)
    (hs : letI := (AlgebraicCurve.baseToFunctionField c).toAlgebra
      Transcendental k (C.germToFunctionField U s)) :
    IsAffineOpen U := by

  let φ : (U : Scheme.{u}) ⟶ Spec (CommRingCat.of k[X]) :=
    (U : Scheme.{u}).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (Polynomial.eval₂RingHom ((U.ι ≫ c).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)
        (U.topIso.inv s)))

  haveI : IsProper φ := Scheme.Opens.isProper_toSpecPolynomial_of_maximal c
    (valuationRing_stalk_of_smoothOfRelativeDimension_one c) U s hU

  haveI : LocallyQuasiFinite φ := LocallyQuasiFinite.of_finite_preimage_singleton φ
    (Scheme.Opens.finite_preimage_singleton_toSpecPolynomial c U s hs)

  haveI : IsFinite φ := IsFinite.of_isProper_of_locallyQuasiFinite φ
  exact isAffine_of_isAffineHom φ
end S_AlgebraicCurve_isAffineOpen_of_maximal_domain
end FermatProofs
end
section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

theorem AlgebraicCurve.isAffineOpen_of_maximal_domain
    {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
    (U : C.Opens) [Nonempty U] (s : Γ(C, U))
    (hU : ∀ x : C, C.germToFunctionField U s ∈
      (algebraMap (C.presheaf.stalk x) C.functionField).range → x ∈ U)
    (hs : letI := (AlgebraicCurve.baseToFunctionField c).toAlgebra
      Transcendental k (C.germToFunctionField U s)) :
    IsAffineOpen U := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_isAffineOpen_of_maximal_domain.solution
end
section
namespace FermatProofs.S_AlgebraicCurve_Place_exists_not_mem_and_forall_ne_mem
attribute [-instance] AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply
attribute [-simp] AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_Place_exists_not_mem_and_forall_ne_mem.AlgebraicCurve"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor Divisor.degree Divisor.degree_single IsCurveOver LSpace ell ConstantsAreBase ell_zero_eq_one_of_constantsAreBase stichtenothGenusExists_of_isCurveOver one_le_deg"
namespace Place
p2m_export "AlgebraicCurve.Place" "deg heightOneSpectrum heightOneSpectrum_asIdeal adicValuation adicValuation_ne_zero adicValuation_coe toValuationSubring adicValuation_le_one_of_mem"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem _root_.AlgebraicCurve.Place.adicValuation_le_one_iff_mem (v : Place K F) {f : F} :
    v.adicValuation f ≤ 1 ↔ f ∈ v.toValuationSubring := by
  refine ⟨fun h => ?_, v.adicValuation_le_one_of_mem⟩
  by_contra hf
  have hf0 : f ≠ 0 := fun h0 => hf (h0 ▸ v.toValuationSubring.zero_mem)
  have hinv : f⁻¹ ∈ v.toValuationSubring :=
    (v.toValuationSubring.mem_or_inv_mem f).resolve_left hf

  have hmax : (⟨f⁻¹, hinv⟩ : v.toValuationSubring) ∈
      IsLocalRing.maximalIdeal v.toValuationSubring := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    apply hf
    have h1 : (((u⁻¹ : (v.toValuationSubring)ˣ) : v.toValuationSubring) : F) * f⁻¹ = 1 := by
      have h := congrArg (fun a : v.toValuationSubring => (a : F)) u.inv_mul
      simpa [hu] using h
    have h2 : (((u⁻¹ : (v.toValuationSubring)ˣ) : v.toValuationSubring) : F) = f := by
      rw [eq_inv_of_mul_eq_one_left h1, inv_inv]
    rw [← h2]
    exact SetLike.coe_mem _

  have hlt : v.adicValuation f⁻¹ < 1 := by
    have := (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem v.heightOneSpectrum
      (⟨f⁻¹, hinv⟩ : v.toValuationSubring)).mpr (by rwa [heightOneSpectrum_asIdeal])
    rwa [← v.adicValuation_coe] at this
  rw [map_inv₀] at hlt
  have hpos : 0 < v.adicValuation f := zero_lt_iff.mpr (v.adicValuation_ne_zero hf0)
  have : 1 < v.adicValuation f := (inv_lt_one₀ hpos).mp hlt
  exact absurd h (not_le.mpr this)

p2m_export "AlgebraicCurve.Place" "adicValuation_le_one_iff_mem"
end AlgebraicCurve.Place

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_Place_exists_not_mem_and_forall_ne_mem.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_Place_exists_not_mem_and_forall_ne_mem.AlgebraicCurve.Place"

theorem solution
    {K F : Type*} [Field K] [PerfectField K] [Field F] [Algebra K F]
    [AlgebraicCurve.IsCurveOver K F] [Algebra.EssFiniteType K F]
    (hC : AlgebraicCurve.ConstantsAreBase K F) (v : AlgebraicCurve.Place K F) :
    ∃ f : F, f ∉ v.toValuationSubring ∧
      ∀ w : AlgebraicCurve.Place K F, w ≠ v → f ∈ w.toValuationSubring := by
  classical
  obtain ⟨_, hfin0, γ, D₀, hR⟩ :=
    AlgebraicCurve.stichtenothGenusExists_of_isCurveOver (K := K) (F := F) hC

  set n : ℕ := γ.toNat + 1 with hn
  set D : Divisor K F := Finsupp.single v (n : ℤ) with hD
  have hdeg : Divisor.degree D = (n : ℤ) * v.deg := Divisor.degree_single v n
  have hvdeg : (1 : ℤ) ≤ v.deg := by exact_mod_cast AlgebraicCurve.one_le_deg v
  have hmax := hR.isMax D
  have hnγ : γ + 1 ≤ (n : ℤ) := by
    have := Int.self_le_toNat γ
    simp only [hn]; push_cast; omega
  have hell : (2 : ℤ) ≤ (ell D : ℤ) := by
    have : (n : ℤ) ≤ Divisor.degree D := by rw [hdeg]; nlinarith
    linarith
  have hell0 : ell (0 : Divisor K F) = 1 := ell_zero_eq_one_of_constantsAreBase hC

  have hnot : ¬ (LSpace D ≤ LSpace (0 : Divisor K F)) := by
    intro hle
    haveI := hfin0
    have hle' : Module.finrank K (LSpace D) ≤ Module.finrank K (LSpace (0 : Divisor K F)) :=
      LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion hle)
        (Submodule.inclusion_injective hle)
    have : (ell D : ℤ) ≤ (ell (0 : Divisor K F) : ℤ) := by exact_mod_cast hle'
    rw [hell0] at this
    push_cast at this
    linarith
  obtain ⟨f, hfD, hf0⟩ := Set.not_subset.mp hnot
  have hfD' : f ∈ LSpace D := hfD
  refine ⟨f, ?_, ?_⟩
  ·
    intro hfv
    apply hf0
    show f ∈ LSpace (0 : Divisor K F)
    intro w
    rw [Finsupp.coe_zero, Pi.zero_apply, WithZero.exp_zero]
    by_cases hw : w = v
    · subst hw; exact w.adicValuation_le_one_of_mem hfv
    · have h := hfD' w
      have hDw : D w = 0 := by rw [hD, Finsupp.single_apply, if_neg (Ne.symm hw)]
      rwa [hDw, WithZero.exp_zero] at h
  · intro w hw
    have h := hfD' w
    have hDw : D w = 0 := by rw [hD, Finsupp.single_apply, if_neg (Ne.symm hw)]
    rw [hDw, WithZero.exp_zero] at h
    exact (w.adicValuation_le_one_iff_mem).mp h
end S_AlgebraicCurve_Place_exists_not_mem_and_forall_ne_mem
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong
attribute [-simp] AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single
attribute [-simp] ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal

theorem AlgebraicCurve.Place.exists_not_mem_and_forall_ne_mem
    {K F : Type*} [Field K] [PerfectField K] [Field F] [Algebra K F]
    [AlgebraicCurve.IsCurveOver K F] [Algebra.EssFiniteType K F]
    (hC : AlgebraicCurve.ConstantsAreBase K F) (v : AlgebraicCurve.Place K F) :
    ∃ f : F, f ∉ v.toValuationSubring ∧
      ∀ w : AlgebraicCurve.Place K F, w ≠ v → f ∈ w.toValuationSubring := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_Place_exists_not_mem_and_forall_ne_mem.solution
end
section
namespace FermatProofs.S_AlgebraicCurve_exists_transcendental_mem_range_stalk_iff_ne
attribute [-instance] AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def
attribute [-simp] AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen
attribute [-simp] ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq

open CategoryTheory AlgebraicGeometry AlgebraicCurve

universe u

theorem solution
    {K : Type u} [Field K] [IsAlgClosed K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (Q : C) (hQ : IsClosed ({Q} : Set C)) :
    letI := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    ∃ f : C.functionField, Transcendental K f ∧
      ∀ x : C, f ∈ (algebraMap (C.presheaf.stalk x) C.functionField).range ↔ x ≠ Q := by
  letI hKF : Algebra K C.functionField := (AlgebraicCurve.baseToFunctionField c).toAlgebra

  haveI : IsCurveOver K C.functionField :=
    AlgebraicCurve.isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one c
      (RingEquiv.refl _) (fun _ => rfl)
  haveI := SmoothOfRelativeDimension.smooth 1 c
  haveI : LocallyOfFiniteType c := inferInstance
  haveI : Algebra.EssFiniteType K C.functionField := AlgebraicCurve.essFiniteType_functionField c

  obtain ⟨vQ, hvQ⟩ := AlgebraicCurve.exists_place_range_stalk_eq c Q hQ
  have hC : ConstantsAreBase K C.functionField :=
    AlgebraicCurve.constantsAreBase_of_deg_eq_one vQ (IsCurveOver.deg_eq_one_of_isAlgClosed vQ)

  obtain ⟨f, hfQ, hfw⟩ := AlgebraicCurve.Place.exists_not_mem_and_forall_ne_mem hC vQ
  refine ⟨f, ?_, ?_⟩
  ·
    intro halg
    apply hfQ
    obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one K f
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible halg.isIntegral))
    rw [← ha]
    exact vQ.algebraMap_mem' a
  · intro x
    constructor
    · rintro hx rfl
      rw [hvQ] at hx
      exact hfQ hx
    · intro hx
      by_cases hxc : IsClosed ({x} : Set C)
      ·
        obtain ⟨vx, hvx⟩ := AlgebraicCurve.exists_place_range_stalk_eq c x hxc
        have hne : vx ≠ vQ := by
          intro h
          exact hx (AlgebraicCurve.eq_of_range_stalk_eq c x Q (by rw [hvx, hvQ, h]))
        show f ∈ (algebraMap (C.presheaf.stalk x) C.functionField).range
        rw [hvx]
        exact hfw vx hne
      ·
        have hxg : x = genericPoint C := by
          by_contra h
          exact hxc (AlgebraicCurve.isClosed_singleton_of_ne_genericPoint c x h)
        subst hxg
        refine ⟨f, ?_⟩
        change (C.presheaf.stalkSpecializes (genericPoint_specializes (genericPoint C))).hom f = f
        have : C.presheaf.stalkSpecializes (genericPoint_specializes (genericPoint C)) = 𝟙 _ :=
          TopCat.Presheaf.stalkSpecializes_refl _ _
        rw [this]
        rfl
end S_AlgebraicCurve_exists_transcendental_mem_range_stalk_iff_ne
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring
attribute [-simp] AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat
attribute [-simp] ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq

open CategoryTheory AlgebraicGeometry

universe u

theorem AlgebraicCurve.exists_transcendental_mem_range_stalk_iff_ne
    {K : Type u} [Field K] [IsAlgClosed K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (Q : C) (hQ : IsClosed ({Q} : Set C)) :
    letI := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    ∃ f : C.functionField, Transcendental K f ∧
      ∀ x : C, f ∈ (algebraMap (C.presheaf.stalk x) C.functionField).range ↔ x ≠ Q := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_exists_transcendental_mem_range_stalk_iff_ne.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Opens_range_algebraMap_functionField_eq_iInf

set_option autoImplicit false
set_option maxHeartbeats 1600000

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Opens_range_algebraMap_functionField_eq_iInf.AlgebraicGeometry TopologicalSpace Opposite"

universe u

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.germToFunctionField IsIntegral Scheme exists_isAffineOpen_mem_and_subset IsAffineOpen functionField_isScalarTower"
namespace GermFunctionFieldRestriction
p2m_open "AlgebraicGeometry"

variable {X : Scheme.{u}} [IsIntegral X]

theorem germToFunctionField_map {U V : X.Opens} [Nonempty U] [Nonempty V] (i : V ⟶ U) (s : Γ(X, U)) :
    (X.germToFunctionField V).hom ((X.presheaf.map i.op).hom s) = (X.germToFunctionField U).hom s := by
  change (X.presheaf.map i.op ≫ X.germToFunctionField V).hom s = _
  rw [Scheme.germToFunctionField, X.presheaf.germ_res]

end AlgebraicGeometry.GermFunctionFieldRestriction

open AlgebraicGeometry.GermFunctionFieldRestriction in
theorem solution
    {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) [Nonempty U] :
    (algebraMap Γ(X, U) X.functionField).range =
      ⨅ (x : X) (_ : x ∈ U), (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  classical
  apply le_antisymm
  ·
    refine le_iInf₂ fun x hx => ?_
    letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U)
    haveI : IsScalarTower Γ(X, U) (X.presheaf.stalk x) X.functionField :=
      functionField_isScalarTower X U ⟨x, hx⟩
    rintro _ ⟨a, rfl⟩
    exact ⟨algebraMap Γ(X, U) (X.presheaf.stalk x) a,
      (IsScalarTower.algebraMap_apply Γ(X, U) _ X.functionField a).symm⟩
  ·
    intro f hf

    have hW : ∀ x : U, ∃ W : X.Opens, IsAffineOpen W ∧ (x : X) ∈ W ∧ (W : Set X) ⊆ U := fun x =>
      exists_isAffineOpen_mem_and_subset x.2
    choose W hWaff hxW hWU using hW
    haveI hWne : ∀ x : U, Nonempty (W x) := fun x => ⟨⟨x, hxW x⟩⟩

    have hsec : ∀ x : U, ∃ s : Γ(X, W x), (X.germToFunctionField (W x)).hom s = f := by
      intro x
      have hfx : f ∈ (algebraMap Γ(X, W x) X.functionField).range := by
        rw [(hWaff x).range_algebraMap_functionField_eq_iInf]
        refine Subring.mem_iInf.mpr fun y => Subring.mem_iInf.mpr fun hy => ?_
        exact (Subring.mem_iInf.mp ((Subring.mem_iInf.mp hf) y)) (hWU x hy)
      obtain ⟨s, hs⟩ := hfx
      exact ⟨s, hs⟩
    choose sf hsf using hsec

    have hcompat : TopCat.Presheaf.IsCompatible X.sheaf.1 W sf := by
      intro x y
      haveI : Nonempty ((W x ⊓ W y : X.Opens)) := by
        obtain ⟨z, hz⟩ := nonempty_preirreducible_inter (W x).isOpen (W y).isOpen
          ⟨x, hxW x⟩ ⟨y, hxW y⟩
        exact ⟨⟨z, hz⟩⟩
      apply X.germToFunctionField_injective (W x ⊓ W y)
      change (X.germToFunctionField (W x ⊓ W y)).hom ((X.presheaf.map _).hom (sf x)) =
        (X.germToFunctionField (W x ⊓ W y)).hom ((X.presheaf.map _).hom (sf y))
      rw [germToFunctionField_map, germToFunctionField_map, hsf, hsf]

    have hcover : U ≤ iSup W := fun z hz => Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hxW ⟨z, hz⟩⟩
    obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' W U (fun x => homOfLE (hWU x)) hcover sf hcompat
    refine ⟨s, ?_⟩

    obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty U)
    let i0 : U := ⟨x, hx⟩
    have hres : (X.presheaf.map (homOfLE (hWU i0)).op).hom s = sf i0 := hs i0
    change (X.germToFunctionField U).hom s = f
    rw [← germToFunctionField_map (homOfLE (hWU i0)) s]
    exact (congrArg (fun t => (X.germToFunctionField (W i0)).hom t) hres).trans (hsf i0)
end S_AlgebraicGeometry_Scheme_Opens_range_algebraMap_functionField_eq_iInf
end FermatProofs
end
section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

theorem AlgebraicGeometry.Scheme.Opens.range_algebraMap_functionField_eq_iInf
    {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) [Nonempty U] :
    (algebraMap Γ(X, U) X.functionField).range =
      ⨅ (x : X) (_ : x ∈ U), (algebraMap (X.presheaf.stalk x) X.functionField).range := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Opens_range_algebraMap_functionField_eq_iInf.solution
end
section
namespace FermatProofs.S_AlgebraicCurve_exists_isAffineOpen_forall_mem_of_finset
attribute [-instance] AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring
attribute [-simp] AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat
attribute [-simp] ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial AlgebraicGeometry.Polynomial"

theorem solution
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
    (F : Finset C) : ∃ U : C.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U := by
  classical

  have hinf := AlgebraicCurve.infinite_setOf_isClosed_singleton c
  obtain ⟨Q, hQ, hQF⟩ := (hinf.diff F.finite_toSet).nonempty
  obtain ⟨Q', hQ', hQ'Q⟩ := (hinf.diff (Set.finite_singleton Q)).nonempty
  simp only [Set.mem_setOf_eq] at hQ hQ'

  obtain ⟨f, hf, hfQ⟩ := AlgebraicCurve.exists_transcendental_mem_range_stalk_iff_ne c Q hQ

  let U : C.Opens := ⟨({Q} : Set C)ᶜ, hQ.isOpen_compl⟩
  have hU_mem : ∀ x : C, x ∈ U ↔ x ≠ Q := fun x => by
    change x ∈ ({Q} : Set C)ᶜ ↔ x ≠ Q
    simp
  haveI : Nonempty U := ⟨⟨Q', (hU_mem Q').mpr (by simpa using hQ'Q)⟩⟩

  have hfU : f ∈ (algebraMap Γ(C, U) C.functionField).range := by
    rw [AlgebraicGeometry.Scheme.Opens.range_algebraMap_functionField_eq_iInf]
    simp only [Subring.mem_iInf]
    exact fun x hx => (hfQ x).mpr ((hU_mem x).mp hx)
  obtain ⟨s, hs⟩ := hfU
  have hgerm : C.germToFunctionField U s = f := hs
  refine ⟨U, ?_, fun x hx => (hU_mem x).mpr fun h => hQF (h ▸ hx)⟩

  refine AlgebraicCurve.isAffineOpen_of_maximal_domain c U s (fun x hx => ?_) ?_
  · rw [hgerm] at hx
    exact (hU_mem x).mpr ((hfQ x).mp hx)
  · rw [hgerm]
    exact hf
end S_AlgebraicCurve_exists_isAffineOpen_forall_mem_of_finset
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy
attribute [-instance] WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
attribute [-simp] AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul
attribute [-simp] AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero
attribute [-simp] AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq

universe u

open CategoryTheory AlgebraicGeometry Polynomial

theorem AlgebraicCurve.exists_isAffineOpen_forall_mem_of_finset
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
    (F : Finset C) : ∃ U : C.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_exists_isAffineOpen_forall_mem_of_finset.solution
end
