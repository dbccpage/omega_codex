import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoverComap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CochainPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CupProduct
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.PullbackDifferenceCoboundary
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.CoboundaryOfSliceCoboundaries
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.DifferentialUnitPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianGlobalFunctionsOfFibre
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.PullbackAffineSectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.PullbackComposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.RefinementEquivSeparated
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_map_app_unitPullback_eq_unitPullback_comp

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

theorem solution
    {R R' R'' : Type u} [CommRing R] [CommRing R'] [CommRing R''] {X X' Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of R')) (πX' : X' ⟶ Spec (CommRingCat.of R'')) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (g : X' ⟶ X) [IsAffineHom g]
    (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w))
    (hlam' : ∀ w : (𝒲.comap g).ι, (𝒲.comap g).U w ≤ (g ≫ h) ⁻¹ᵁ 𝒦.U (lam w))
    (n : ℕ) (z : (OModulePresheaf.unit πY).cochain 𝒦 n) (s : (𝒲.comap g).Idx n) :
    (X'.presheaf.map (homOfLE (𝒲.comap_inter_le g s)).op).hom
        ((g.app (𝒲.inter s)).hom (OModulePresheaf.unitPullback (πX := πX) h 𝒲 𝒦 lam hlam n z s))
      = OModulePresheaf.unitPullback (πX := πX') (g ≫ h) (𝒲.comap g) 𝒦 lam hlam' n z s := by
  classical
  by_cases hinj : Function.Injective (lam ∘ s.1)
  · rw [OModulePresheaf.unitPullback_apply_of_injective (πX := πX) h 𝒲 𝒦 lam hlam n z s hinj,
      OModulePresheaf.unitPullback_apply_of_injective (πX := πX') (g ≫ h) (𝒲.comap g) 𝒦 lam hlam' n z s hinj,
      map_zsmul, map_zsmul]
    congr 1
    have key : h.app (𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj)) ≫
        X.presheaf.map (homOfLE (𝒲.inter_le_preimage_inter_sortIdx h 𝒦 lam hlam s hinj)).op ≫
          g.app (𝒲.inter s) ≫ X'.presheaf.map (homOfLE (𝒲.comap_inter_le g s)).op =
        h.app (𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj)) ≫ g.app (h ⁻¹ᵁ 𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj)) ≫
          X'.presheaf.map (homOfLE ((𝒲.comap g).inter_le_preimage_inter_sortIdx (g ≫ h) 𝒦 lam hlam' s hinj)).op := by
      congr 1
      rw [Scheme.Hom.naturality_assoc, ← Functor.map_comp]
      rfl
    have e := congrArg (fun φ => φ.hom (z (𝒲.sortIdx 𝒦 lam s hinj))) key
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e
    exact e
  · rw [OModulePresheaf.unitPullback_apply_of_not_injective (πX := πX) h 𝒲 𝒦 lam hlam n z s hinj,
      OModulePresheaf.unitPullback_apply_of_not_injective (πX := πX') (g ≫ h) (𝒲.comap g) 𝒦 lam hlam' n z s hinj]
    change (X'.presheaf.map (homOfLE (𝒲.comap_inter_le g s)).op).hom ((g.app (𝒲.inter s)).hom (0 : Γ(X, 𝒲.inter s))) =
      (0 : Γ(X', (𝒲.comap g).inter s))
    rw [map_zero, map_zero]
end S_AlgebraicGeometry_OModulePresheaf_map_app_unitPullback_eq_unitPullback_comp
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

theorem AlgebraicGeometry.OModulePresheaf.map_app_unitPullback_eq_unitPullback_comp
    {R R' R'' : Type u} [CommRing R] [CommRing R'] [CommRing R''] {X X' Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of R')) (πX' : X' ⟶ Spec (CommRingCat.of R'')) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (g : X' ⟶ X) [IsAffineHom g]
    (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w))
    (hlam' : ∀ w : (𝒲.comap g).ι, (𝒲.comap g).U w ≤ (g ≫ h) ⁻¹ᵁ 𝒦.U (lam w))
    (n : ℕ) (z : (OModulePresheaf.unit πY).cochain 𝒦 n) (s : (𝒲.comap g).Idx n) :
    (X'.presheaf.map (homOfLE (𝒲.comap_inter_le g s)).op).hom
        ((g.app (𝒲.inter s)).hom (OModulePresheaf.unitPullback (πX := πX) h 𝒲 𝒦 lam hlam n z s))
      = OModulePresheaf.unitPullback (πX := πX') (g ≫ h) (𝒲.comap g) 𝒦 lam hlam' n z s := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_map_app_unitPullback_eq_unitPullback_comp.solution
end
section

namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_d_eq_unitPullback_mul_sub_fst_sub_snd_of_d_one_eq_zero
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left
attribute [-simp] NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false
set_option maxHeartbeats 3200000

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra~schemeHomOverComp GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_d_eq_unitPullback_mul_sub_fst_sub_snd_of_d_one_eq_zero.GoodReductionJacobian"
open scoped TensorProduct DirectSum

universe u

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "AbelianSchemePropertyBundle schemeHomOverComp RelativeGroupLaw AbelianSchemePropertyBundle.bijective_appTop_fibre_of_isPullback"
namespace PrimitiveDegreeOneClass
p2m_open "GoodReductionJacobian"

theorem unitPullback_congr {R R' : Type u} [CommRing R] [CommRing R'] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of R')) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h h' : X ⟶ Y) (e : h = h') (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (hlam' : ∀ w, 𝒲.U w ≤ h' ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ)
    (z : (OModulePresheaf.unit πY).cochain 𝒦 n) :
    OModulePresheaf.unitPullback (πX := πX) h 𝒲 𝒦 lam hlam n z = OModulePresheaf.unitPullback (πX := πX) h' 𝒲 𝒦 lam hlam' n z := by
  subst e; rfl

theorem unitPullback_const_one {R R' : Type u} [CommRing R] [CommRing R'] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of R')) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (j₀ : 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U ((fun _ => j₀) w))
    (z : (OModulePresheaf.unit πY).cochain 𝒦 1) :
    OModulePresheaf.unitPullback (πX := πX) h 𝒲 𝒦 (fun _ => j₀) hlam 1 z = 0 := by
  funext s
  rw [Pi.zero_apply]
  apply OModulePresheaf.unitPullback_apply_of_not_injective
  intro hinj
  have := @hinj 0 1 rfl
  exact absurd this (by decide)

theorem unitPullback_zero {R R' : Type u} [CommRing R] [CommRing R'] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of R')) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ) :
    OModulePresheaf.unitPullback (πX := πX) h 𝒲 𝒦 lam hlam n (0 : (OModulePresheaf.unit πY).cochain 𝒦 n) = 0 := by
  classical
  funext s
  rw [Pi.zero_apply]
  by_cases hinj : Function.Injective (lam ∘ s.1)
  · rw [OModulePresheaf.unitPullback_apply_of_injective (πX := πX) h 𝒲 𝒦 lam hlam n 0 s hinj]
    change _ • (X.presheaf.map _).hom ((h.app _).hom (0 : Γ(Y, _))) = (0 : Γ(X, _))
    rw [map_zero, map_zero, smul_zero]
  · exact OModulePresheaf.unitPullback_apply_of_not_injective (πX := πX) h 𝒲 𝒦 lam hlam n 0 s hinj

end GoodReductionJacobian.PrimitiveDegreeOneClass

open GoodReductionJacobian.PrimitiveDegreeOneClass

theorem solution
    (k : Type u) [Field k] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (𝒦 : A.OrderedAffineCover)
    (𝒲 : (pullback f f).OrderedAffineCover) (lam₁ lam₂ lam₃ : 𝒲.ι → 𝒦.ι)
    (h₁ : ∀ w, 𝒲.U w ≤ pullback.fst f f ⁻¹ᵁ 𝒦.U (lam₁ w))
    (h₂ : ∀ w, 𝒲.U w ≤ pullback.snd f f ⁻¹ᵁ 𝒦.U (lam₂ w))
    (h₃ : ∀ w, 𝒲.U w ≤ (L.mul (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩).1 ⁻¹ᵁ 𝒦.U (lam₃ w))
    (z : (OModulePresheaf.unit f).cochain 𝒦 1) (hz : (OModulePresheaf.unit f).d 𝒦 1 z = 0) :
    ∃ b : (OModulePresheaf.unit (pullback.fst f f ≫ f)).cochain 𝒲 0,
      (OModulePresheaf.unit (pullback.fst f f ≫ f)).d 𝒲 0 b =
        OModulePresheaf.unitPullback (πX := pullback.fst f f ≫ f) (L.mul (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩).1 𝒲 𝒦 lam₃ h₃ 1 z -
          OModulePresheaf.unitPullback (πX := pullback.fst f f ≫ f) (pullback.fst f f) 𝒲 𝒦 lam₁ h₁ 1 z -
          OModulePresheaf.unitPullback (πX := pullback.fst f f ≫ f) (pullback.snd f f) 𝒲 𝒦 lam₂ h₂ 1 z := by
  classical

  haveI : IsProper f := hA.proper
  let e : Spec (CommRingCat.of k) ⟶ A := (L.one (𝟙 _)).1
  have he : e ≫ f = 𝟙 _ := (L.one (𝟙 _)).2
  let p₁ := pullback.fst f f
  let p₂ := pullback.snd f f
  let μ : pullback f f ⟶ A := (L.mul (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩).1
  have hμ : μ ≫ f = pullback.fst f f ≫ f :=
    (L.mul (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩).2

  have hX : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop).hom := by
    refine GoodReductionJacobian.AbelianSchemePropertyBundle.bijective_appTop_fibre_of_isPullback hA (RingHom.id k) f (𝟙 A) ?_
    have hid : Spec.map (CommRingCat.ofHom (RingHom.id k)) = 𝟙 _ := by rw [CommRingCat.ofHom_id]; exact Spec.map_id _
    rw [hid]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩

  let iX : A ⟶ pullback f f := pullback.lift (𝟙 A) (f ≫ e) (by rw [Category.id_comp, Category.assoc, he, Category.comp_id])
  let iY : A ⟶ pullback f f := pullback.lift (f ≫ e) (𝟙 A) (by rw [Category.id_comp, Category.assoc, he, Category.comp_id])
  have hiX₁ : iX ≫ pullback.fst f f = 𝟙 A := pullback.lift_fst _ _ _
  have hiX₂ : iX ≫ pullback.snd f f = f ≫ e := pullback.lift_snd _ _ _
  have hiY₁ : iY ≫ pullback.fst f f = f ≫ e := pullback.lift_fst _ _ _
  have hiY₂ : iY ≫ pullback.snd f f = 𝟙 A := pullback.lift_snd _ _ _
  haveI : IsClosedImmersion iX := by
    have : IsClosedImmersion (iX ≫ pullback.fst f f) := by rw [hiX₁]; infer_instance
    exact IsClosedImmersion.of_comp iX (pullback.fst f f)
  haveI : IsClosedImmersion iY := by
    have : IsClosedImmersion (iY ≫ pullback.snd f f) := by rw [hiY₂]; infer_instance
    exact IsClosedImmersion.of_comp iY (pullback.snd f f)

  have hone : ∀ (g : A ⟶ Spec (CommRingCat.of k)) (hg : g = f), (⟨f ≫ e, by rw [Category.assoc, he, Category.comp_id]⟩ : SchemeHomOver f f) = L.one f := by
    intro g hg
    have := L.one_natural (𝟙 _) f f (Category.comp_id f)
    rw [← this]
    rfl
  have hμX : iX ≫ μ = 𝟙 A := by
    have hψ : iX ≫ (pullback.fst f f ≫ f) = f := by rw [← Category.assoc, hiX₁, Category.id_comp]
    have key := L.mul_natural (pullback.fst f f ≫ f) f iX hψ ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩
    have e1 : schemeHomOverComp iX hψ ⟨pullback.fst f f, rfl⟩ = (⟨𝟙 A, Category.id_comp f⟩ : SchemeHomOver f f) := Subtype.ext hiX₁
    have e2 : schemeHomOverComp iX hψ ⟨pullback.snd f f, pullback.condition.symm⟩ = L.one f := by
      rw [← hone f rfl]; exact Subtype.ext hiX₂
    rw [e1, e2, L.mul_one] at key
    exact congrArg Subtype.val key
  have hμY : iY ≫ μ = 𝟙 A := by
    have hψ : iY ≫ (pullback.fst f f ≫ f) = f := by rw [← Category.assoc, hiY₁, Category.assoc, he, Category.comp_id]
    have key := L.mul_natural (pullback.fst f f ≫ f) f iY hψ ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩
    have e1 : schemeHomOverComp iY hψ ⟨pullback.fst f f, rfl⟩ = L.one f := by
      rw [← hone f rfl]; exact Subtype.ext hiY₁
    have e2 : schemeHomOverComp iY hψ ⟨pullback.snd f f, pullback.condition.symm⟩ = (⟨𝟙 A, Category.id_comp f⟩ : SchemeHomOver f f) :=
      Subtype.ext hiY₂
    rw [e1, e2, L.one_mul] at key
    exact congrArg Subtype.val key

  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : 𝒦.ι, e ⁻¹ᵁ 𝒦.U j₀ = ⊤ := by
    have hpt : (e.base (IsLocalRing.closedPoint k) : A) ∈ (⊤ : A.Opens) := trivial
    rw [← 𝒦.iSup_eq_top, TopologicalSpace.Opens.mem_iSup] at hpt
    obtain ⟨j₀, hj⟩ := hpt
    refine ⟨j₀, eq_top_iff.mpr fun x _ => ?_⟩
    have hx : x = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    change e.base x ∈ 𝒦.U j₀
    rw [hx]; exact hj

  set c : (OModulePresheaf.unit (pullback.fst f f ≫ f)).cochain 𝒲 1 :=
    OModulePresheaf.unitPullback (πX := pullback.fst f f ≫ f) μ 𝒲 𝒦 lam₃ h₃ 1 z -
      OModulePresheaf.unitPullback (πX := pullback.fst f f ≫ f) (pullback.fst f f) 𝒲 𝒦 lam₁ h₁ 1 z -
      OModulePresheaf.unitPullback (πX := pullback.fst f f ≫ f) (pullback.snd f f) 𝒲 𝒦 lam₂ h₂ 1 z with hcdef
  have hc : (OModulePresheaf.unit (pullback.fst f f ≫ f)).d 𝒲 1 c = 0 := by
    rw [hcdef, map_sub, map_sub, OModulePresheaf.d_unitPullback, OModulePresheaf.d_unitPullback, OModulePresheaf.d_unitPullback, hz,
      unitPullback_zero, unitPullback_zero, unitPullback_zero, sub_zero, sub_zero]

  have hrestr : ∀ (i : A ⟶ pullback f f) [IsAffineHom i] (s : (𝒲.comap i).Idx 1)
      (g₃ : ∀ w : (𝒲.comap i).ι, (𝒲.comap i).U w ≤ (i ≫ μ) ⁻¹ᵁ 𝒦.U (lam₃ w))
      (g₁ : ∀ w : (𝒲.comap i).ι, (𝒲.comap i).U w ≤ (i ≫ pullback.fst f f) ⁻¹ᵁ 𝒦.U (lam₁ w))
      (g₂ : ∀ w : (𝒲.comap i).ι, (𝒲.comap i).U w ≤ (i ≫ pullback.snd f f) ⁻¹ᵁ 𝒦.U (lam₂ w)),
      (A.presheaf.map (homOfLE (𝒲.comap_inter_le i s)).op).hom ((i.app (𝒲.inter s)).hom (c s)) =
        (OModulePresheaf.unitPullback (πX := f) (i ≫ μ) (𝒲.comap i) 𝒦 lam₃ g₃ 1 z -
          OModulePresheaf.unitPullback (πX := f) (i ≫ pullback.fst f f) (𝒲.comap i) 𝒦 lam₁ g₁ 1 z -
          OModulePresheaf.unitPullback (πX := f) (i ≫ pullback.snd f f) (𝒲.comap i) 𝒦 lam₂ g₂ 1 z) s := by
    intro i _ s g₃ g₁ g₂
    rw [hcdef, Pi.sub_apply, Pi.sub_apply]
    erw [map_sub, map_sub, map_sub, map_sub]
    rw [Pi.sub_apply, Pi.sub_apply,
      OModulePresheaf.map_app_unitPullback_eq_unitPullback_comp (pullback.fst f f ≫ f) f f μ i 𝒲 𝒦 lam₃ h₃ g₃,
      OModulePresheaf.map_app_unitPullback_eq_unitPullback_comp (pullback.fst f f ≫ f) f f (pullback.fst f f) i 𝒲 𝒦 lam₁ h₁ g₁,
      OModulePresheaf.map_app_unitPullback_eq_unitPullback_comp (pullback.fst f f ≫ f) f f (pullback.snd f f) i 𝒲 𝒦 lam₂ h₂ g₂]
    rfl
  have hle_comp : ∀ (i : A ⟶ pullback f f) [IsAffineHom i] (g : pullback f f ⟶ A) (lam : 𝒲.ι → 𝒦.ι)
      (hl : ∀ w, 𝒲.U w ≤ g ⁻¹ᵁ 𝒦.U (lam w)) (w : (𝒲.comap i).ι), (𝒲.comap i).U w ≤ (i ≫ g) ⁻¹ᵁ 𝒦.U (lam w) := by
    intro i _ g lam hl w
    change i ⁻¹ᵁ 𝒲.U w ≤ (i ≫ g) ⁻¹ᵁ 𝒦.U (lam w)
    rw [Scheme.Hom.comp_preimage]
    exact Scheme.Hom.preimage_mono i (hl w)

  have hslice : ∀ (i : A ⟶ pullback f f) [IsAffineHom i] (hiμ : i ≫ μ = 𝟙 A)
      (q q' : pullback f f ⟶ A) (lamq lamq' : 𝒲.ι → 𝒦.ι) (hq : ∀ w, 𝒲.U w ≤ q ⁻¹ᵁ 𝒦.U (lamq w))
      (hq' : ∀ w, 𝒲.U w ≤ q' ⁻¹ᵁ 𝒦.U (lamq' w)),
      i ≫ q = 𝟙 A → i ≫ q' = f ≫ e →
      ∃ b : (OModulePresheaf.unit f).cochain (𝒲.comap i) 0, (OModulePresheaf.unit f).d (𝒲.comap i) 0 b =
        OModulePresheaf.unitPullback (πX := f) (i ≫ μ) (𝒲.comap i) 𝒦 lam₃ (hle_comp i μ lam₃ h₃) 1 z -
          OModulePresheaf.unitPullback (πX := f) (i ≫ q) (𝒲.comap i) 𝒦 lamq (hle_comp i q lamq hq) 1 z -
          OModulePresheaf.unitPullback (πX := f) (i ≫ q') (𝒲.comap i) 𝒦 lamq' (hle_comp i q' lamq' hq') 1 z := by
    intro i _ hiμ q q' lamq lamq' hq hq' hiq hiq'

    have g₃ : ∀ w : (𝒲.comap i).ι, (𝒲.comap i).U w ≤ (𝟙 A) ⁻¹ᵁ 𝒦.U (lam₃ w) := fun w => by
      rw [← hiμ]; exact hle_comp i μ lam₃ h₃ w
    have g₁ : ∀ w : (𝒲.comap i).ι, (𝒲.comap i).U w ≤ (𝟙 A) ⁻¹ᵁ 𝒦.U (lamq w) := fun w => by
      rw [← hiq]; exact hle_comp i q lamq hq w
    have g₂ : ∀ w : (𝒲.comap i).ι, (𝒲.comap i).U w ≤ (f ≫ e) ⁻¹ᵁ 𝒦.U (lamq' w) := fun w => by
      rw [← hiq']; exact hle_comp i q' lamq' hq' w
    have g₀ : ∀ w : (𝒲.comap i).ι, (𝒲.comap i).U w ≤ (f ≫ e) ⁻¹ᵁ 𝒦.U ((fun _ => j₀) w) := fun w => by
      rw [Scheme.Hom.comp_preimage, hj₀, Scheme.Hom.preimage_top]; exact le_top
    rw [unitPullback_congr f f (i ≫ μ) (𝟙 A) hiμ _ _ _ _ g₃, unitPullback_congr f f (i ≫ q) (𝟙 A) hiq _ _ _ _ g₁,
      unitPullback_congr f f (i ≫ q') (f ≫ e) hiq' _ _ _ _ g₂]
    obtain ⟨b₁, hb₁⟩ := OModulePresheaf.exists_d_zero_eq_unitPullback_sub_unitPullback_of_d_one_eq_zero f f (𝟙 A) (𝒲.comap i) 𝒦
      lam₃ lamq g₃ g₁ z hz
    obtain ⟨b₂, hb₂⟩ := OModulePresheaf.exists_d_zero_eq_unitPullback_sub_unitPullback_of_d_one_eq_zero f f (f ≫ e) (𝒲.comap i) 𝒦
      lamq' (fun _ => j₀) g₂ g₀ z hz
    rw [unitPullback_const_one, sub_zero] at hb₂
    exact ⟨b₁ - b₂, by rw [map_sub, hb₁, hb₂]⟩

  haveI : IsAffineHom iX := inferInstance
  haveI : IsAffineHom iY := inferInstance
  obtain ⟨b, hb⟩ := AlgebraicGeometry.OModulePresheaf.exists_d_eq_of_d_comap_slice_eq_of_bijective_algebraMap f f hX hX e he e he
    (pullback.fst f f) (pullback.snd f f) (IsPullback.of_hasPullback f f) iX hiX₁ hiX₂ iY hiY₁ hiY₂ 𝒲 c hc
    (by
      obtain ⟨b, hb⟩ := hslice iX hμX (pullback.fst f f) (pullback.snd f f) lam₁ lam₂ h₁ h₂ hiX₁ hiX₂
      refine ⟨b, ?_⟩
      rw [hb]; funext s
      exact (hrestr iX s _ _ _).symm)
    (by
      obtain ⟨b, hb⟩ := hslice iY hμY (pullback.snd f f) (pullback.fst f f) lam₂ lam₁ h₂ h₁ hiY₂ hiY₁
      refine ⟨b, ?_⟩
      rw [hb]; funext s
      rw [hrestr iY s (hle_comp iY μ lam₃ h₃) (hle_comp iY _ lam₁ h₁) (hle_comp iY _ lam₂ h₂)]
      simp only [Pi.sub_apply]
      exact sub_right_comm _ _ _)
  exact ⟨b, by rw [hb]⟩
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_d_eq_unitPullback_mul_sub_fst_sub_snd_of_d_one_eq_zero
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left
attribute [-simp] NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct DirectSum

universe u

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_d_eq_unitPullback_mul_sub_fst_sub_snd_of_d_one_eq_zero
    (k : Type u) [Field k] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (𝒦 : A.OrderedAffineCover)
    (𝒲 : (pullback f f).OrderedAffineCover) (lam₁ lam₂ lam₃ : 𝒲.ι → 𝒦.ι)
    (h₁ : ∀ w, 𝒲.U w ≤ pullback.fst f f ⁻¹ᵁ 𝒦.U (lam₁ w))
    (h₂ : ∀ w, 𝒲.U w ≤ pullback.snd f f ⁻¹ᵁ 𝒦.U (lam₂ w))
    (h₃ : ∀ w, 𝒲.U w ≤ (L.mul (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩).1 ⁻¹ᵁ 𝒦.U (lam₃ w))
    (z : (OModulePresheaf.unit f).cochain 𝒦 1) (hz : (OModulePresheaf.unit f).d 𝒦 1 z = 0) :
    ∃ b : (OModulePresheaf.unit (pullback.fst f f ≫ f)).cochain 𝒲 0,
      (OModulePresheaf.unit (pullback.fst f f ≫ f)).d 𝒲 0 b =
        OModulePresheaf.unitPullback (πX := pullback.fst f f ≫ f) (L.mul (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩).1 𝒲 𝒦 lam₃ h₃ 1 z -
          OModulePresheaf.unitPullback (πX := pullback.fst f f ≫ f) (pullback.fst f f) 𝒲 𝒦 lam₁ h₁ 1 z -
          OModulePresheaf.unitPullback (πX := pullback.fst f f ≫ f) (pullback.snd f f) 𝒲 𝒦 lam₂ h₂ 1 z := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_d_eq_unitPullback_mul_sub_fst_sub_snd_of_d_one_eq_zero.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_OrderedAffineCover_exists_refinement_pullback_fst_snd_of_isSeparated

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem solution
    {R : Type u} [CommRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R)) [IsSeparated f]
    (𝒦 : A.OrderedAffineCover) (μ : pullback f f ⟶ A) (hμ : μ ≫ f = pullback.fst f f ≫ f) :
    ∃ (𝒲 : (pullback f f).OrderedAffineCover) (lam₁ lam₂ lam₃ : 𝒲.ι → 𝒦.ι),
      (∀ w, 𝒲.U w ≤ pullback.fst f f ⁻¹ᵁ 𝒦.U (lam₁ w)) ∧
      (∀ w, 𝒲.U w ≤ pullback.snd f f ⁻¹ᵁ 𝒦.U (lam₂ w)) ∧
      (∀ w, 𝒲.U w ≤ μ ⁻¹ᵁ 𝒦.U (lam₃ w)) := by
  classical
  have mem_cover : ∀ y : A, ∃ i, y ∈ 𝒦.U i := fun y => by
    have hy : y ∈ (⊤ : A.Opens) := trivial
    rw [← 𝒦.iSup_eq_top] at hy
    exact TopologicalSpace.Opens.mem_iSup.mp hy
  have box : ∀ i j : 𝒦.ι, IsAffineOpen (pullback.fst f f ⁻¹ᵁ 𝒦.U i ⊓ pullback.snd f f ⁻¹ᵁ 𝒦.U j) :=
    fun i j => (Scheme.Pullback.isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
      f f (𝒦.U i) (𝒦.isAffineOpen i) (𝒦.U j) (𝒦.isAffineOpen j)).1

  let γ : pullback f f ⟶ pullback (μ ≫ f) f := pullback.lift (𝟙 _) μ (Category.id_comp (μ ≫ f))
  haveI : IsClosedImmersion γ := inferInstance
  have box3 : ∀ i j l : 𝒦.ι,
      IsAffineOpen (pullback.fst f f ⁻¹ᵁ 𝒦.U i ⊓ pullback.snd f f ⁻¹ᵁ 𝒦.U j ⊓ μ ⁻¹ᵁ 𝒦.U l) := by
    intro i j l
    have h2 := (Scheme.Pullback.isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
      (μ ≫ f) f _ (box i j) (𝒦.U l) (𝒦.isAffineOpen l)).1
    have h3 := h2.preimage γ
    have e : γ ⁻¹ᵁ (pullback.fst (μ ≫ f) f ⁻¹ᵁ (pullback.fst f f ⁻¹ᵁ 𝒦.U i ⊓ pullback.snd f f ⁻¹ᵁ 𝒦.U j) ⊓
        pullback.snd (μ ≫ f) f ⁻¹ᵁ 𝒦.U l) =
        pullback.fst f f ⁻¹ᵁ 𝒦.U i ⊓ pullback.snd f f ⁻¹ᵁ 𝒦.U j ⊓ μ ⁻¹ᵁ 𝒦.U l := by
      rw [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.lift_fst,
        pullback.lift_snd, Scheme.Hom.id_preimage]
    rwa [e] at h3
  refine ⟨{ ι := 𝒦.ι × 𝒦.ι × 𝒦.ι
            instLinearOrder := (inferInstance : LinearOrder (𝒦.ι ×ₗ 𝒦.ι ×ₗ 𝒦.ι))
            U := fun w => pullback.fst f f ⁻¹ᵁ 𝒦.U w.1 ⊓ pullback.snd f f ⁻¹ᵁ 𝒦.U w.2.1 ⊓ μ ⁻¹ᵁ 𝒦.U w.2.2
            isAffineOpen := fun w => box3 w.1 w.2.1 w.2.2
            iSup_eq_top := ?_ }, fun w => w.1, fun w => w.2.1, fun w => w.2.2, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    obtain ⟨i, hi⟩ := mem_cover ((pullback.fst f f).base x)
    obtain ⟨j, hj⟩ := mem_cover ((pullback.snd f f).base x)
    obtain ⟨l, hl⟩ := mem_cover (μ.base x)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨(i, j, l), ⟨⟨hi, hj⟩, hl⟩⟩
  · intro w; exact inf_le_left.trans inf_le_left
  · intro w; exact inf_le_left.trans inf_le_right
  · intro w; exact inf_le_right
end S_AlgebraicGeometry_Scheme_OrderedAffineCover_exists_refinement_pullback_fst_snd_of_isSeparated
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
theorem AlgebraicGeometry.Scheme.OrderedAffineCover.exists_refinement_pullback_fst_snd_of_isSeparated
    {R : Type u} [CommRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R)) [IsSeparated f]
    (𝒦 : A.OrderedAffineCover) (μ : pullback f f ⟶ A) (hμ : μ ≫ f = pullback.fst f f ≫ f) :
    ∃ (𝒲 : (pullback f f).OrderedAffineCover) (lam₁ lam₂ lam₃ : 𝒲.ι → 𝒦.ι),
      (∀ w, 𝒲.U w ≤ pullback.fst f f ⁻¹ᵁ 𝒦.U (lam₁ w)) ∧
      (∀ w, 𝒲.U w ≤ pullback.snd f f ⁻¹ᵁ 𝒦.U (lam₂ w)) ∧
      (∀ w, 𝒲.U w ≤ μ ⁻¹ᵁ 𝒦.U (lam₃ w)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_OrderedAffineCover_exists_refinement_pullback_fst_snd_of_isSeparated.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_linearMap_apply_eq_unitPullback

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem solution
    {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of R)) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (hh : h ≫ πY = πX)
    (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ) :
    ∃ L : (OModulePresheaf.unit πY).cochain 𝒦 n →ₗ[R] (OModulePresheaf.unit πX).cochain 𝒲 n,
      ∀ z, L z = OModulePresheaf.unitPullback (πX := πX) h 𝒲 𝒦 lam hlam n z := by
  classical
  subst hh
  refine ⟨{ toFun := fun z => OModulePresheaf.unitPullback (πX := h ≫ πY) h 𝒲 𝒦 lam hlam n z
            map_add' := ?_
            map_smul' := ?_ }, fun z => rfl⟩
  · intro z₁ z₂
    funext s
    by_cases hinj : Function.Injective (lam ∘ s.1)
    · rw [Pi.add_apply, OModulePresheaf.unitPullback_apply_of_injective _ _ _ _ _ _ _ _ hinj,
        OModulePresheaf.unitPullback_apply_of_injective _ _ _ _ _ _ _ _ hinj,
        OModulePresheaf.unitPullback_apply_of_injective _ _ _ _ _ _ _ _ hinj]
      erw [map_add, map_add, smul_add]
      try rfl
    · rw [Pi.add_apply, OModulePresheaf.unitPullback_apply_of_not_injective _ _ _ _ _ _ _ _ hinj,
        OModulePresheaf.unitPullback_apply_of_not_injective _ _ _ _ _ _ _ _ hinj,
        OModulePresheaf.unitPullback_apply_of_not_injective _ _ _ _ _ _ _ _ hinj, add_zero]
  · intro r z
    funext s
    by_cases hinj : Function.Injective (lam ∘ s.1)
    · rw [Pi.smul_apply, RingHom.id_apply, OModulePresheaf.unitPullback_apply_of_injective _ _ _ _ _ _ _ _ hinj,
        OModulePresheaf.unitPullback_apply_of_injective _ _ _ _ _ _ _ _ hinj]
      letI i1 := Scheme.TwoAffineOpenCover.algebraOfHom πY (𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj))
      letI i2 := Scheme.TwoAffineOpenCover.algebraOfHom (h ≫ πY) (𝒲.inter s)
      change (((Equiv.Perm.sign (Tuple.sort (lam ∘ s.1)) : ℤˣ) : ℤ)) • (X.presheaf.map (homOfLE (𝒲.inter_le_preimage_inter_sortIdx h 𝒦 lam hlam s hinj)).op).hom ((h.app (𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj))).hom (algebraMap R Γ(Y, 𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj)) r * (show Γ(Y, 𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj)) from z (𝒲.sortIdx 𝒦 lam s hinj)))) =
        algebraMap R Γ(X, 𝒲.inter s) r * ((((Equiv.Perm.sign (Tuple.sort (lam ∘ s.1)) : ℤˣ) : ℤ)) • (X.presheaf.map (homOfLE (𝒲.inter_le_preimage_inter_sortIdx h 𝒦 lam hlam s hinj)).op).hom ((h.app (𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj))).hom (show Γ(Y, 𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj)) from z (𝒲.sortIdx 𝒦 lam s hinj))))
      rw [map_mul, map_mul, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]
      congr 1
      change ((πY.appLE ⊤ (𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj)) le_top ≫ h.appLE (𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj)) (𝒲.inter s) (𝒲.inter_le_preimage_inter_sortIdx h 𝒦 lam hlam s hinj))).hom
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r) =
        ((h ≫ πY).appLE ⊤ (𝒲.inter s) le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)
      rw [Scheme.Hom.appLE_comp_appLE]
    · rw [Pi.smul_apply, OModulePresheaf.unitPullback_apply_of_not_injective _ _ _ _ _ _ _ _ hinj,
        OModulePresheaf.unitPullback_apply_of_not_injective _ _ _ _ _ _ _ _ hinj, smul_zero]
end S_AlgebraicGeometry_OModulePresheaf_exists_linearMap_apply_eq_unitPullback
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.exists_linearMap_apply_eq_unitPullback
    {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of R)) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (hh : h ≫ πY = πX)
    (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ) :
    ∃ L : (OModulePresheaf.unit πY).cochain 𝒦 n →ₗ[R] (OModulePresheaf.unit πX).cochain 𝒲 n,
      ∀ z, L z = OModulePresheaf.unitPullback (πX := πX) h 𝒲 𝒦 lam hlam n z := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_linearMap_apply_eq_unitPullback.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_d_eq_unitPullback_inv_add_unitPullback_id_of_d_one_eq_zero
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst
attribute [-simp] NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra~schemeHomOverComp GoodReductionJacobian"

universe u

namespace AntiInv

theorem le_preimage_comp {X Y Z : Scheme.{u}} (g : X ⟶ Y) (g' : Y ⟶ Z) {U : X.Opens} {V : Y.Opens} {W : Z.Opens}
    (hU : U ≤ g ⁻¹ᵁ V) (hV : V ≤ g' ⁻¹ᵁ W) : U ≤ (g ≫ g') ⁻¹ᵁ W := fun x hx => hV (hU hx)

theorem unitPullback_eq_zero_of_subsingleton {R R' : Type u} [CommRing R] [CommRing R'] {X Y : Scheme.{u}}
    {πX : X ⟶ Spec (.of R')} {πY : Y ⟶ Spec (.of R)} (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover)
    (𝒦 : Y.OrderedAffineCover) [Subsingleton 𝒦.ι] (lam : 𝒲.ι → 𝒦.ι) (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w))
    (n : ℕ) (z : (OModulePresheaf.unit πY).cochain 𝒦 (n + 1)) :
    OModulePresheaf.unitPullback (πX := πX) h 𝒲 𝒦 lam hlam (n + 1) z = 0 := by
  funext s
  rw [OModulePresheaf.unitPullback_apply_of_not_injective]
  · rfl
  · intro hinj
    have h01 : (0 : Fin (n + 2)) = 1 := hinj (Subsingleton.elim _ _)
    exact absurd h01 (by simp)

end AntiInv

open AntiInv in
theorem solution
    (k : Type u) [Field k] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (𝒦 𝒲 : A.OrderedAffineCover) (lam₁ lam₂ : 𝒲.ι → 𝒦.ι)
    (h₁ : ∀ w, 𝒲.U w ≤ (L.inv f ⟨𝟙 A, Category.id_comp f⟩).1 ⁻¹ᵁ 𝒦.U (lam₁ w))
    (h₂ : ∀ w, 𝒲.U w ≤ (𝟙 A) ⁻¹ᵁ 𝒦.U (lam₂ w))
    (z : (OModulePresheaf.unit f).cochain 𝒦 1) (hz : (OModulePresheaf.unit f).d 𝒦 1 z = 0) :
    ∃ b : (OModulePresheaf.unit f).cochain 𝒲 0,
      (OModulePresheaf.unit f).d 𝒲 0 b =
        OModulePresheaf.unitPullback (πX := f) (L.inv f ⟨𝟙 A, Category.id_comp f⟩).1 𝒲 𝒦 lam₁ h₁ 1 z +
          OModulePresheaf.unitPullback (πX := f) (𝟙 A) 𝒲 𝒦 lam₂ h₂ 1 z := by
  classical
  haveI : IsProper f := hA.proper
  haveI : IsSeparated f := inferInstance

  let ι : A ⟶ A := (L.inv f ⟨𝟙 A, Category.id_comp f⟩).1
  have hι : ι ≫ f = f := (L.inv f ⟨𝟙 A, Category.id_comp f⟩).2
  let e : Spec (CommRingCat.of k) ⟶ A := (L.one (𝟙 (Spec (CommRingCat.of k)))).1
  have he : e ≫ f = 𝟙 _ := (L.one (𝟙 (Spec (CommRingCat.of k)))).2
  let μ : pullback f f ⟶ A :=
    (L.mul (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩).1
  have hμ : μ ≫ f = pullback.fst f f ≫ f :=
    (L.mul (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩).2

  have w : 𝟙 A ≫ f = ι ≫ f := by rw [Category.id_comp, hι]
  let δ : A ⟶ pullback f f := pullback.lift (𝟙 A) ι w
  have hδ1 : δ ≫ pullback.fst f f = 𝟙 A := pullback.lift_fst _ _ _
  have hδ2 : δ ≫ pullback.snd f f = ι := pullback.lift_snd _ _ _
  have hδμ : δ ≫ μ = f ≫ e := by
    have hψ : δ ≫ (pullback.fst f f ≫ f) = f := by rw [← Category.assoc, hδ1, Category.id_comp]
    have h := congrArg Subtype.val
      (L.mul_natural (pullback.fst f f ≫ f) f δ hψ ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩)
    have hx : schemeHomOverComp δ hψ ⟨pullback.fst f f, rfl⟩ = ⟨𝟙 A, Category.id_comp f⟩ := Subtype.ext hδ1
    have hy : schemeHomOverComp δ hψ ⟨pullback.snd f f, pullback.condition.symm⟩ =
        L.inv f ⟨𝟙 A, Category.id_comp f⟩ := Subtype.ext hδ2
    rw [hx, hy, L.mul_inv_cancel, ← L.one_natural (𝟙 _) f f (Category.comp_id f)] at h
    exact h
  have hδf : δ ≫ (pullback.fst f f ≫ f) = f := by rw [← Category.assoc, hδ1, Category.id_comp]
  haveI : IsAffineHom δ := by
    have : IsAffineHom (δ ≫ pullback.fst f f) := by rw [hδ1]; infer_instance
    exact IsAffineHom.of_comp δ (pullback.fst f f)

  let zt : (OModulePresheaf.unit f).cochain 𝒲 1 := OModulePresheaf.unitPullback (πX := f) (𝟙 A) 𝒲 𝒦 lam₂ h₂ 1 z
  have hzt : (OModulePresheaf.unit f).d 𝒲 1 zt = 0 := by
    obtain ⟨L2, hL2⟩ := AlgebraicGeometry.OModulePresheaf.exists_linearMap_apply_eq_unitPullback f f (𝟙 A)
      (Category.id_comp f) 𝒲 𝒦 lam₂ h₂ 2
    change (OModulePresheaf.unit f).d 𝒲 1 (OModulePresheaf.unitPullback (πX := f) (𝟙 A) 𝒲 𝒦 lam₂ h₂ 1 z) = 0
    rw [AlgebraicGeometry.OModulePresheaf.d_unitPullback, hz, ← hL2, map_zero]

  obtain ⟨𝒲', l₁, l₂, l₃, hl₁, hl₂, hl₃⟩ :=
    AlgebraicGeometry.Scheme.OrderedAffineCover.exists_refinement_pullback_fst_snd_of_isSeparated f 𝒲 μ hμ
  obtain ⟨b', hb'⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_d_eq_unitPullback_mul_sub_fst_sub_snd_of_d_one_eq_zero
      k f L hA 𝒲 𝒲' l₁ l₂ l₃ hl₁ hl₂ hl₃ zt hzt

  let 𝒱 : A.OrderedAffineCover := 𝒲'.comap δ
  have hv : ∀ v, 𝒱.U v ≤ δ ⁻¹ᵁ 𝒲'.U (id v) := fun v => le_rfl
  have hv1 : ∀ v, 𝒱.U v ≤ (𝟙 A) ⁻¹ᵁ 𝒲.U (l₁ v) := fun v => hδ1 ▸ le_preimage_comp δ (pullback.fst f f) (hv v) (hl₁ v)
  have hv2 : ∀ v, 𝒱.U v ≤ ι ⁻¹ᵁ 𝒲.U (l₂ v) := fun v => hδ2 ▸ le_preimage_comp δ (pullback.snd f f) (hv v) (hl₂ v)
  have hv3 : ∀ v, 𝒱.U v ≤ (δ ≫ μ) ⁻¹ᵁ 𝒲.U (l₃ v) := fun v => le_preimage_comp δ μ (hv v) (hl₃ v)

  let S : Submodule k ((OModulePresheaf.unit f).cochain 𝒱 1) := LinearMap.range ((OModulePresheaf.unit f).d 𝒱 0)

  have ha : OModulePresheaf.unitPullback (πX := f) δ 𝒱 𝒲' id hv 1
        (OModulePresheaf.unitPullback (πX := pullback.fst f f ≫ f) μ 𝒲' 𝒲 l₃ hl₃ 1 zt) -
      OModulePresheaf.unitPullback (πX := f) (δ ≫ μ) 𝒱 𝒲 l₃ hv3 1 zt ∈ S :=
    AlgebraicGeometry.OModulePresheaf.unitPullback_unitPullback_sub_mem_of_d_eq_zero f (pullback.fst f f ≫ f) f
      δ μ (δ ≫ μ) rfl 𝒱 𝒲' 𝒲 id l₃ l₃ rfl hv hl₃ hv3 1 zt hzt
  have hb : OModulePresheaf.unitPullback (πX := f) δ 𝒱 𝒲' id hv 1
        (OModulePresheaf.unitPullback (πX := pullback.fst f f ≫ f) (pullback.fst f f) 𝒲' 𝒲 l₁ hl₁ 1 zt) -
      OModulePresheaf.unitPullback (πX := f) (𝟙 A) 𝒱 𝒲 l₁ hv1 1 zt ∈ S :=
    AlgebraicGeometry.OModulePresheaf.unitPullback_unitPullback_sub_mem_of_d_eq_zero f (pullback.fst f f ≫ f) f
      δ (pullback.fst f f) (𝟙 A) hδ1.symm 𝒱 𝒲' 𝒲 id l₁ l₁ rfl hv hl₁ hv1 1 zt hzt
  have hc : OModulePresheaf.unitPullback (πX := f) δ 𝒱 𝒲' id hv 1
        (OModulePresheaf.unitPullback (πX := pullback.fst f f ≫ f) (pullback.snd f f) 𝒲' 𝒲 l₂ hl₂ 1 zt) -
      OModulePresheaf.unitPullback (πX := f) ι 𝒱 𝒲 l₂ hv2 1 zt ∈ S :=
    AlgebraicGeometry.OModulePresheaf.unitPullback_unitPullback_sub_mem_of_d_eq_zero f (pullback.fst f f ≫ f) f
      δ (pullback.snd f f) ι hδ2.symm 𝒱 𝒲' 𝒲 id l₂ l₂ rfl hv hl₂ hv2 1 zt hzt

  have hd : OModulePresheaf.unitPullback (πX := f) δ 𝒱 𝒲' id hv 1
        (OModulePresheaf.unitPullback (πX := pullback.fst f f ≫ f) μ 𝒲' 𝒲 l₃ hl₃ 1 zt) -
      OModulePresheaf.unitPullback (πX := f) δ 𝒱 𝒲' id hv 1
        (OModulePresheaf.unitPullback (πX := pullback.fst f f ≫ f) (pullback.fst f f) 𝒲' 𝒲 l₁ hl₁ 1 zt) -
      OModulePresheaf.unitPullback (πX := f) δ 𝒱 𝒲' id hv 1
        (OModulePresheaf.unitPullback (πX := pullback.fst f f ≫ f) (pullback.snd f f) 𝒲' 𝒲 l₂ hl₂ 1 zt) ∈ S := by
    obtain ⟨Lδ, hLδ⟩ := AlgebraicGeometry.OModulePresheaf.exists_linearMap_apply_eq_unitPullback f (pullback.fst f f ≫ f)
      δ hδf 𝒱 𝒲' id hv 1
    rw [← hLδ, ← hLδ, ← hLδ, ← map_sub, ← map_sub, ← hb', hLδ,
      ← AlgebraicGeometry.OModulePresheaf.d_unitPullback]
    exact LinearMap.mem_range_self _ _

  have he' : OModulePresheaf.unitPullback (πX := f) (δ ≫ μ) 𝒱 𝒲 l₃ hv3 1 zt ∈ S := by

    have hpt : (e.base (IsLocalRing.closedPoint k) : A) ∈ (⊤ : A.Opens) := trivial
    rw [← 𝒲.iSup_eq_top, TopologicalSpace.Opens.mem_iSup] at hpt
    obtain ⟨i₀, hi₀⟩ := hpt
    let 𝒮 := Scheme.OrderedAffineCover.ofAffine (Spec (CommRingCat.of k))
    haveI : Subsingleton 𝒮.ι := (inferInstance : Subsingleton PUnit)
    have hlamf : ∀ v, 𝒱.U v ≤ f ⁻¹ᵁ 𝒮.U ((fun _ => PUnit.unit) v) := fun v => le_top
    have hlame : ∀ s, 𝒮.U s ≤ e ⁻¹ᵁ 𝒲.U ((fun _ => i₀) s) := by
      intro s x _
      have hx : x = IsLocalRing.closedPoint k := Subsingleton.elim _ _
      rw [hx]; exact hi₀
    have hlam3 : ∀ v, 𝒱.U v ≤ (δ ≫ μ) ⁻¹ᵁ 𝒲.U ((fun _ => i₀) v) := fun v =>
      hδμ ▸ le_preimage_comp f e (hlamf v) (hlame PUnit.unit)
    have h1 := AlgebraicGeometry.OModulePresheaf.unitPullback_unitPullback_sub_mem_of_d_eq_zero f (𝟙 _) f
      f e (δ ≫ μ) hδμ 𝒱 𝒮 𝒲 (fun _ => PUnit.unit) (fun _ => i₀) (fun _ => i₀) rfl hlamf hlame hlam3 1 zt hzt
    rw [AntiInv.unitPullback_eq_zero_of_subsingleton, zero_sub] at h1
    obtain ⟨b3, hb3⟩ := AlgebraicGeometry.OModulePresheaf.exists_d_zero_eq_unitPullback_sub_unitPullback_of_d_one_eq_zero
      f f (δ ≫ μ) 𝒱 𝒲 l₃ (fun _ => i₀) hv3 hlam3 zt hzt
    have h2 : OModulePresheaf.unitPullback (πX := f) (δ ≫ μ) 𝒱 𝒲 l₃ hv3 1 zt -
        OModulePresheaf.unitPullback (πX := f) (δ ≫ μ) 𝒱 𝒲 (fun _ => i₀) hlam3 1 zt ∈ S := ⟨b3, hb3⟩
    have hB := (S.neg_mem_iff).mp h1
    have h3 := S.add_mem h2 hB
    simpa only [sub_add_cancel] using h3

  have key : OModulePresheaf.unitPullback (πX := f) (𝟙 A) 𝒱 𝒲 l₁ hv1 1 zt +
      OModulePresheaf.unitPullback (πX := f) ι 𝒱 𝒲 l₂ hv2 1 zt ∈ S := by
    have hμS := S.add_mem ha he'
    simp only [sub_add_cancel] at hμS

    have hsum := S.sub_mem hμS hd

    have := S.sub_mem (S.sub_mem hsum hb) hc
    convert this using 1
    abel

  let uu : (OModulePresheaf.unit f).cochain 𝒲 1 :=
    OModulePresheaf.unitPullback (πX := f) (L.inv f ⟨𝟙 A, Category.id_comp f⟩).1 𝒲 𝒦 lam₁ h₁ 1 z +
      OModulePresheaf.unitPullback (πX := f) (𝟙 A) 𝒲 𝒦 lam₂ h₂ 1 z
  have hu0 : (OModulePresheaf.unit f).d 𝒲 1 uu = 0 := by
    obtain ⟨L1, hL1⟩ := AlgebraicGeometry.OModulePresheaf.exists_linearMap_apply_eq_unitPullback f f ι hι 𝒲 𝒦 lam₁ h₁ 2
    obtain ⟨L2, hL2⟩ := AlgebraicGeometry.OModulePresheaf.exists_linearMap_apply_eq_unitPullback f f (𝟙 A)
      (Category.id_comp f) 𝒲 𝒦 lam₂ h₂ 2
    change (OModulePresheaf.unit f).d 𝒲 1 (OModulePresheaf.unitPullback (πX := f) ι 𝒲 𝒦 lam₁ h₁ 1 z +
      OModulePresheaf.unitPullback (πX := f) (𝟙 A) 𝒲 𝒦 lam₂ h₂ 1 z) = 0
    rw [map_add, AlgebraicGeometry.OModulePresheaf.d_unitPullback, AlgebraicGeometry.OModulePresheaf.d_unitPullback, hz,
      ← hL1, ← hL2, map_zero, map_zero, add_zero]
  have hkey2 : OModulePresheaf.unitPullback (πX := f) (𝟙 A) 𝒱 𝒲 l₁ hv1 1 uu ∈ S := by
    obtain ⟨L1, hL1⟩ := AlgebraicGeometry.OModulePresheaf.exists_linearMap_apply_eq_unitPullback f f (𝟙 A)
      (Category.id_comp f) 𝒱 𝒲 l₁ hv1 1
    have hsplit : OModulePresheaf.unitPullback (πX := f) (𝟙 A) 𝒱 𝒲 l₁ hv1 1 uu =
        OModulePresheaf.unitPullback (πX := f) (𝟙 A) 𝒱 𝒲 l₁ hv1 1
            (OModulePresheaf.unitPullback (πX := f) ι 𝒲 𝒦 lam₁ h₁ 1 z) +
          OModulePresheaf.unitPullback (πX := f) (𝟙 A) 𝒱 𝒲 l₁ hv1 1 zt := by
      rw [← hL1, ← hL1, ← hL1, ← map_add]
    rw [hsplit]

    have hg1 : ∀ v, 𝒱.U v ≤ ι ⁻¹ᵁ 𝒦.U ((lam₁ ∘ l₁) v) := fun v =>
      (Category.id_comp ι) ▸ le_preimage_comp (𝟙 A) ι (hv1 v) (h₁ (l₁ v))
    have hg := AlgebraicGeometry.OModulePresheaf.unitPullback_unitPullback_sub_mem_of_d_eq_zero f f f
      (𝟙 A) ι ι (Category.id_comp ι).symm 𝒱 𝒲 𝒦 l₁ lam₁ (lam₁ ∘ l₁) rfl hv1 h₁ hg1 1 z hz
    have hh1 : ∀ v, 𝒱.U v ≤ ι ⁻¹ᵁ 𝒦.U ((lam₂ ∘ l₂) v) := fun v =>
      (Category.comp_id ι) ▸ le_preimage_comp ι (𝟙 A) (hv2 v) (h₂ (l₂ v))
    have hh := AlgebraicGeometry.OModulePresheaf.unitPullback_unitPullback_sub_mem_of_d_eq_zero f f f
      ι (𝟙 A) ι (Category.comp_id ι).symm 𝒱 𝒲 𝒦 l₂ lam₂ (lam₂ ∘ l₂) rfl hv2 h₂ hh1 1 z hz
    obtain ⟨bi, hbi⟩ := AlgebraicGeometry.OModulePresheaf.exists_d_zero_eq_unitPullback_sub_unitPullback_of_d_one_eq_zero
      f f ι 𝒱 𝒦 (lam₁ ∘ l₁) (lam₂ ∘ l₂) hg1 hh1 z hz
    have hi : OModulePresheaf.unitPullback (πX := f) ι 𝒱 𝒦 (lam₁ ∘ l₁) hg1 1 z -
        OModulePresheaf.unitPullback (πX := f) ι 𝒱 𝒦 (lam₂ ∘ l₂) hh1 1 z ∈ S := ⟨bi, hbi⟩

    have := S.add_mem (S.sub_mem (S.add_mem hg hi) hh) key
    convert this using 1
    change _ = _ - (OModulePresheaf.unitPullback (πX := f) ι 𝒱 𝒲 l₂ hv2 1 zt - _) + _
    abel

  obtain ⟨e₀, eH, -, heH⟩ := AlgebraicGeometry.OModulePresheaf.exists_HSucc_equiv_unitPullback_id_of_isSeparated f 𝒲 𝒱 l₁ hv1
  obtain ⟨huv, heq⟩ := heH 0 ⟨uu, hu0⟩
  have hzero : eH 0 (Submodule.Quotient.mk ⟨uu, hu0⟩) = 0 := by
    rw [heq, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact hkey2
  rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hzero
  obtain ⟨b, hb⟩ := hzero
  exact ⟨b, hb⟩
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_d_eq_unitPullback_inv_add_unitPullback_id_of_d_one_eq_zero
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left
attribute [-simp] NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_d_eq_unitPullback_inv_add_unitPullback_id_of_d_one_eq_zero
    (k : Type u) [Field k] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (𝒦 𝒲 : A.OrderedAffineCover) (lam₁ lam₂ : 𝒲.ι → 𝒦.ι)
    (h₁ : ∀ w, 𝒲.U w ≤ (L.inv f ⟨𝟙 A, Category.id_comp f⟩).1 ⁻¹ᵁ 𝒦.U (lam₁ w))
    (h₂ : ∀ w, 𝒲.U w ≤ (𝟙 A) ⁻¹ᵁ 𝒦.U (lam₂ w))
    (z : (OModulePresheaf.unit f).cochain 𝒦 1) (hz : (OModulePresheaf.unit f).d 𝒦 1 z = 0) :
    ∃ b : (OModulePresheaf.unit f).cochain 𝒲 0,
      (OModulePresheaf.unit f).d 𝒲 0 b =
        OModulePresheaf.unitPullback (πX := f) (L.inv f ⟨𝟙 A, Category.id_comp f⟩).1 𝒲 𝒦 lam₁ h₁ 1 z +
          OModulePresheaf.unitPullback (πX := f) (𝟙 A) 𝒲 𝒦 lam₂ h₂ 1 z := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_d_eq_unitPullback_inv_add_unitPullback_id_of_d_one_eq_zero.solution
end
