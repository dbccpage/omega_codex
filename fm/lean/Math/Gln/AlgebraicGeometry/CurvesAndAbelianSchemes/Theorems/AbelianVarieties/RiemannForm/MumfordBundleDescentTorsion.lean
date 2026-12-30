import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RiemannForm
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.TensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidalBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.DualMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianGlobalFunctionsOfBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RigidifiedLineBundles.PicardCompatibleIsomorphismUnique
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RigidifiedLineBundles.PicardCompatibleIsomorphismExists
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.TrivializationCompatibility
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.TranslationAdditive
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.CompUnit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.ThetaGroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianFiniteFlatOfUnit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianMultiplicationSurjectiveOfFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.SmoothPreconnected
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafDescent.EffectiveFlatAffineHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianLiftsDifferByTorsionPoint
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.FreeActionDescentData
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.TranslationFixedPointFree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.MumfordBundleZeroSlice
section
namespace FermatProofs.S_AlgebraicGeometry_RiemannForm_nonempty_pullback_oneProdTranslation_mumfordBundle_iso_of_nonempty_pullback_translation_iso

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation"

namespace MumfordInvariance

variable {k : Type} [Field k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)

theorem oneProdTranslation_comp_addMor (x : Pt f) :
    pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L x)
        (by rw [Category.assoc, translation_over]; exact pullback.condition) ≫ addMor f L =
      addMor f L ≫ translation f L x := by
  set τ := pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L x)
        (by rw [Category.assoc, translation_over]; exact pullback.condition) with hτ
  have h1 : τ ≫ pullback.fst f f = pullback.fst f f := pullback.lift_fst _ _ _
  have h2 : τ ≫ pullback.snd f f = pullback.snd f f ≫ translation f L x := pullback.lift_snd _ _ _
  have hbase : τ ≫ (pullback.fst f f ≫ f) = pullback.fst f f ≫ f := by rw [← Category.assoc, h1]
  have hsnd : pullback.snd f f ≫ f = pullback.fst f f ≫ f := pullback.condition.symm

  let P1 : SchemeHomOver (pullback.fst f f ≫ f) f := ⟨pullback.fst f f, rfl⟩
  let P2 : SchemeHomOver (pullback.fst f f ≫ f) f := ⟨pullback.snd f f, hsnd⟩
  let cQ : SchemeHomOver (pullback.fst f f ≫ f) f := ⟨pullback.fst f f ≫ f ≫ x.1, by
    rw [Category.assoc, Category.assoc, x.2, specMap_algebraMap_self, Category.comp_id]⟩

  have hL := congrArg Subtype.val (L.mul_natural (pullback.fst f f ≫ f) (pullback.fst f f ≫ f) τ hbase P1 P2)
  have hL1 : schemeHomOverComp τ hbase P1 = P1 := Subtype.ext h1
  have hL2 : schemeHomOverComp τ hbase P2 =
      L.mul (pullback.fst f f ≫ f) P2 cQ := by
    have h := L.mul_natural f (pullback.fst f f ≫ f) (pullback.snd f f) hsnd RelativeGroupLaw.idPoint (constPt f x)
    have ha : schemeHomOverComp (pullback.snd f f) hsnd (RelativeGroupLaw.idPoint (f := f)) = P2 :=
      Subtype.ext (Category.comp_id _)
    have hb : schemeHomOverComp (pullback.snd f f) hsnd (constPt f x) = cQ := by
      apply Subtype.ext
      change pullback.snd f f ≫ f ≫ x.1 = pullback.fst f f ≫ f ≫ x.1
      rw [← Category.assoc, hsnd, Category.assoc]
    rw [ha, hb] at h
    rw [← h]
    exact Subtype.ext h2
  rw [hL1, hL2] at hL

  have hR := congrArg Subtype.val (L.mul_natural f (pullback.fst f f ≫ f) (addMor f L) (addMor_over f L)
    RelativeGroupLaw.idPoint (constPt f x))
  have hR1 : schemeHomOverComp (addMor f L) (addMor_over f L) (RelativeGroupLaw.idPoint (f := f)) =
      L.mul (pullback.fst f f ≫ f) P1 P2 := Subtype.ext (Category.comp_id _)
  have hR2 : schemeHomOverComp (addMor f L) (addMor_over f L) (constPt f x) = cQ := by
    apply Subtype.ext
    change addMor f L ≫ f ≫ x.1 = pullback.fst f f ≫ f ≫ x.1
    rw [← Category.assoc, addMor_over, Category.assoc]
  rw [hR1, hR2, L.mul_assoc] at hR

  change τ ≫ (L.mul (pullback.fst f f ≫ f) P1 P2).1 = addMor f L ≫ (L.mul f RelativeGroupLaw.idPoint (constPt f x)).1
  exact hL.trans hR.symm

noncomputable def invUnique {X : Scheme.{0}} {N M M' : X.Modules} (d : N ⊗ M ≅ 𝟙_ _) (d' : N ⊗ M' ≅ 𝟙_ _) : M' ≅ M :=
  (λ_ M').symm ≪≫ (d.symm ⊗ᵢ Iso.refl M') ≪≫ (β_ N M ⊗ᵢ Iso.refl M') ≪≫ α_ M N M' ≪≫ (Iso.refl M ⊗ᵢ d') ≪≫ ρ_ M

end MumfordInvariance

open MumfordInvariance in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (Q : L.AlgPoints hc k)
    (hQ : Nonempty ((Scheme.Modules.pullback (translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))).obj 𝓛 ≅ 𝓛)) :
    Nonempty ((Scheme.Modules.pullback
        (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))
          (by rw [Category.assoc, translation_over]; exact pullback.condition))).obj (mumfordBundle f L 𝓛) ≅
      mumfordBundle f L 𝓛) := by
  obtain ⟨eQ⟩ := hQ
  let x := RelativeGroupLaw.AlgPoints.toPoint Q
  let T := translation f L x
  let τ := pullback.lift (pullback.fst f f) (pullback.snd f f ≫ T)
    (by rw [Category.assoc, translation_over]; exact pullback.condition)
  have h1 : τ ≫ pullback.fst f f = pullback.fst f f := pullback.lift_fst _ _ _
  have h2 : τ ≫ pullback.snd f f = pullback.snd f f ≫ T := pullback.lift_snd _ _ _
  have h3 : τ ≫ addMor f L = addMor f L ≫ T := oneProdTranslation_comp_addMor L x
  let Lv := Scheme.Modules.dual 𝓛
  obtain ⟨d⟩ := (AlgebraicGeometry.Scheme.Modules.IsInvertible.dual_monoidalV2 h𝓛).2

  let d' : 𝓛 ⊗ (Scheme.Modules.pullback T).obj Lv ≅ 𝟙_ _ :=
    (eQ.symm ⊗ᵢ Iso.refl _) ≪≫ (Scheme.Modules.pullbackTensorObjIso T 𝓛 Lv).symm ≪≫
      (Scheme.Modules.pullback T).mapIso d ≪≫ Scheme.Modules.pullbackTensorUnitObjIso T
  let eQv : (Scheme.Modules.pullback T).obj Lv ≅ Lv := invUnique d d'

  let E1 : (Scheme.Modules.pullback τ).obj ((Scheme.Modules.pullback (addMor f L)).obj 𝓛) ≅
      (Scheme.Modules.pullback (addMor f L)).obj 𝓛 :=
    (Scheme.Modules.pullbackComp τ (addMor f L)).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr h3).app 𝓛 ≪≫
      ((Scheme.Modules.pullbackComp (addMor f L) T).app 𝓛).symm ≪≫ (Scheme.Modules.pullback (addMor f L)).mapIso eQ
  let E2 : (Scheme.Modules.pullback τ).obj ((Scheme.Modules.pullback (pullback.fst f f)).obj Lv) ≅
      (Scheme.Modules.pullback (pullback.fst f f)).obj Lv :=
    (Scheme.Modules.pullbackComp τ (pullback.fst f f)).app Lv ≪≫ (Scheme.Modules.pullbackCongr h1).app Lv
  let E3 : (Scheme.Modules.pullback τ).obj ((Scheme.Modules.pullback (pullback.snd f f)).obj Lv) ≅
      (Scheme.Modules.pullback (pullback.snd f f)).obj Lv :=
    (Scheme.Modules.pullbackComp τ (pullback.snd f f)).app Lv ≪≫ (Scheme.Modules.pullbackCongr h2).app Lv ≪≫
      ((Scheme.Modules.pullbackComp (pullback.snd f f) T).app Lv).symm ≪≫ (Scheme.Modules.pullback (pullback.snd f f)).mapIso eQv
  refine ⟨?_⟩
  change (Scheme.Modules.pullback τ).obj (_ ⊗ (_ ⊗ _)) ≅ _ ⊗ (_ ⊗ _)
  exact Scheme.Modules.pullbackTensorObjIso τ _ _ ≪≫ (E1 ⊗ᵢ (Scheme.Modules.pullbackTensorObjIso τ _ _ ≪≫ (E2 ⊗ᵢ E3)))
end S_AlgebraicGeometry_RiemannForm_nonempty_pullback_oneProdTranslation_mumfordBundle_iso_of_nonempty_pullback_translation_iso
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.RiemannForm.nonempty_pullback_oneProdTranslation_mumfordBundle_iso_of_nonempty_pullback_translation_iso
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (Q : L.AlgPoints hc k)
    (hQ : Nonempty ((Scheme.Modules.pullback (translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))).obj 𝓛 ≅ 𝓛)) :
    Nonempty ((Scheme.Modules.pullback
        (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))
          (by rw [Category.assoc, translation_over]; exact pullback.condition))).obj (mumfordBundle f L 𝓛) ≅
      mumfordBundle f L 𝓛) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RiemannForm_nonempty_pullback_oneProdTranslation_mumfordBundle_iso_of_nonempty_pullback_translation_iso.solution
end
section

namespace FermatProofs.S_AlgebraicGeometry_RiemannForm_exists_cocycle_oneProdTranslation_of_rigidified_of_forall_torsion_nonempty_iso
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc
attribute [-simp] NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation"

namespace RigCoh

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

lemma pullbackComp_inv_app_pullbackUnitIso :
    (Scheme.Modules.pullbackComp f g).inv.app _ ≫
      (Scheme.Modules.pullback f).map (Scheme.Modules.pullbackUnitIso g).hom ≫ (Scheme.Modules.pullbackUnitIso f).hom =
      (Scheme.Modules.pullbackUnitIso (f ≫ g)).hom := by
  have h := (AlgebraicGeometry.Scheme.Modules.pullbackComp_hom_app_comp_pullbackUnitIso_hom f g).symm
  calc (Scheme.Modules.pullbackComp f g).inv.app _ ≫
      (Scheme.Modules.pullback f).map (Scheme.Modules.pullbackUnitIso g).hom ≫ (Scheme.Modules.pullbackUnitIso f).hom
      = (Scheme.Modules.pullbackComp f g).inv.app _ ≫ ((Scheme.Modules.pullbackComp f g).hom.app _ ≫
          (Scheme.Modules.pullbackUnitIso (f ≫ g)).hom) := by congr 1
    _ = (Scheme.Modules.pullbackUnitIso (f ≫ g)).hom := by erw [Iso.inv_hom_id_app_assoc]

section coh

p2m_open "AlgebraicGeometry.Scheme.Modules"

variable {T' T A' : Scheme.{u}}

lemma pullbackCongr_hom_app_eq {q q' : T ⟶ A'} (H : q = q') (N : A'.Modules) :
    (pullbackCongr H).hom.app N = eqToHom (by rw [H]) := by
  subst H; simp [pullbackCongr]

lemma pullbackCongr_inv_app_eq {q q' : T ⟶ A'} (H : q = q') (N : A'.Modules) :
    (pullbackCongr H).inv.app N = eqToHom (by rw [H]) := by
  subst H; simp [pullbackCongr]

lemma assoc_app {W : Scheme.{u}} (f : T' ⟶ T) (g : T ⟶ W) (h : W ⟶ A') (N : A'.Modules) :
    (Scheme.Modules.pullback f).map ((pullbackComp g h).inv.app N) ≫
      (pullbackComp f g).hom.app ((Scheme.Modules.pullback h).obj N) ≫ (pullbackComp (f ≫ g) h).hom.app N =
    (pullbackComp f (g ≫ h)).hom.app N ≫ eqToHom (by rw [Category.assoc]) := by
  have := NatTrans.congr_app (pseudofunctor_associativity f g h) N
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Category.id_comp, eqToHom_app] at this
  try erw [Category.id_comp] at this
  exact (Iso.inv_comp_eq ((pullbackComp f (g ≫ h)).app N)).1 this

end coh

section coh2

p2m_open "AlgebraicGeometry.Scheme.Modules"

variable {T' T A' : Scheme.{u}}

lemma pullbackCongr_refl {q : T ⟶ A'} : pullbackCongr (rfl : q = q) = Iso.refl _ := rfl

lemma congr_comp {W : Scheme.{u}} {q q' : T ⟶ W} (H : q = q') (ι : W ⟶ A') (N : A'.Modules) :
    (pullbackCongr H).hom.app ((Scheme.Modules.pullback ι).obj N) =
      (pullbackComp q ι).hom.app N ≫ eqToHom (by rw [H]) ≫ (pullbackComp q' ι).inv.app N := by
  subst H
  simp only [pullbackCongr, eqToIso_refl, eqToHom_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  exact ((pullbackComp q ι).hom_inv_id_app N).symm

lemma map_congr (lam : T' ⟶ T) {q q' : T ⟶ A'} (H : q = q') (N : A'.Modules) :
    (Scheme.Modules.pullback lam).map ((pullbackCongr H).hom.app N) =
      (pullbackComp lam q).hom.app N ≫ eqToHom (by rw [H]) ≫ (pullbackComp lam q').inv.app N := by
  subst H
  simp only [pullbackCongr, eqToIso_refl, eqToHom_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp,
    CategoryTheory.Functor.map_id]
  first
    | exact ((pullbackComp lam q).hom_inv_id_app N).symm
    | (erw [CategoryTheory.Functor.map_id]; exact ((pullbackComp lam q).hom_inv_id_app N).symm)

lemma assoc_app' {W : Scheme.{u}} (f : T' ⟶ T) (g : T ⟶ W) (h : W ⟶ A') (N : A'.Modules) :
    (pullbackComp f g).inv.app ((Scheme.Modules.pullback h).obj N) ≫
      (Scheme.Modules.pullback f).map ((pullbackComp g h).hom.app N) =
    (pullbackComp (f ≫ g) h).hom.app N ≫ eqToHom (by rw [Category.assoc]) ≫ (pullbackComp f (g ≫ h)).inv.app N := by
  have h1 := assoc_app f g h N

  let α : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj N)) ≅
      (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback (g ≫ h)).obj N) :=
    (Scheme.Modules.pullback f).mapIso ((pullbackComp g h).app N)
  let β : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj N)) ≅
      (Scheme.Modules.pullback (f ≫ g)).obj ((Scheme.Modules.pullback h).obj N) :=
    (pullbackComp f g).app ((Scheme.Modules.pullback h).obj N)
  let γ : (Scheme.Modules.pullback (f ≫ g)).obj ((Scheme.Modules.pullback h).obj N) ≅
      (Scheme.Modules.pullback ((f ≫ g) ≫ h)).obj N := (pullbackComp (f ≫ g) h).app N
  let δ : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback (g ≫ h)).obj N) ≅
      (Scheme.Modules.pullback (f ≫ g ≫ h)).obj N := (pullbackComp f (g ≫ h)).app N
  let η : (Scheme.Modules.pullback (f ≫ g ≫ h)).obj N ≅ (Scheme.Modules.pullback ((f ≫ g) ≫ h)).obj N :=
    eqToIso (by rw [Category.assoc])
  have h2 : α.symm ≪≫ β ≪≫ γ = δ ≪≫ η := Iso.ext h1
  have h3 : β.symm ≪≫ α = γ ≪≫ η.symm ≪≫ δ.symm := by
    have h2' : β ≪≫ γ = α ≪≫ δ ≪≫ η := by
      rw [← h2]; simp
    calc β.symm ≪≫ α = β.symm ≪≫ α ≪≫ (δ ≪≫ η) ≪≫ (δ ≪≫ η).symm := by simp
      _ = β.symm ≪≫ (α ≪≫ δ ≪≫ η) ≪≫ (η.symm ≪≫ δ.symm) := by simp
      _ = β.symm ≪≫ (β ≪≫ γ) ≪≫ (η.symm ≪≫ δ.symm) := by rw [h2']
      _ = γ ≪≫ η.symm ≪≫ δ.symm := by simp
  have h4 := congrArg Iso.hom h3
  simpa [α, β, γ, δ, η, eqToIso] using h4

end coh2

section coh3

p2m_open "AlgebraicGeometry.Scheme.Modules"

variable {T' T A' : Scheme.{u}}

lemma assoc_app'' {W : Scheme.{u}} (f : T' ⟶ T) (g : T ⟶ W) (h : W ⟶ A') (N : A'.Modules) :
    (Scheme.Modules.pullback f).map ((pullbackComp g h).inv.app N) =
      (pullbackComp f (g ≫ h)).hom.app N ≫ eqToHom (by rw [Category.assoc]) ≫ (pullbackComp (f ≫ g) h).inv.app N ≫
        (pullbackComp f g).inv.app ((Scheme.Modules.pullback h).obj N) := by
  have h1 := assoc_app f g h N
  let α : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj N)) ≅
      (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback (g ≫ h)).obj N) :=
    (Scheme.Modules.pullback f).mapIso ((pullbackComp g h).app N)
  let β : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj N)) ≅
      (Scheme.Modules.pullback (f ≫ g)).obj ((Scheme.Modules.pullback h).obj N) :=
    (pullbackComp f g).app ((Scheme.Modules.pullback h).obj N)
  let γ : (Scheme.Modules.pullback (f ≫ g)).obj ((Scheme.Modules.pullback h).obj N) ≅
      (Scheme.Modules.pullback ((f ≫ g) ≫ h)).obj N := (pullbackComp (f ≫ g) h).app N
  let δ : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback (g ≫ h)).obj N) ≅
      (Scheme.Modules.pullback (f ≫ g ≫ h)).obj N := (pullbackComp f (g ≫ h)).app N
  let η : (Scheme.Modules.pullback (f ≫ g ≫ h)).obj N ≅ (Scheme.Modules.pullback ((f ≫ g) ≫ h)).obj N :=
    eqToIso (by rw [Category.assoc])
  have h2 : α.symm ≪≫ β ≪≫ γ = δ ≪≫ η := Iso.ext h1
  have h3 : α.symm = δ ≪≫ η ≪≫ γ.symm ≪≫ β.symm := by
    calc α.symm = (α.symm ≪≫ β ≪≫ γ) ≪≫ (γ.symm ≪≫ β.symm) := by simp
      _ = (δ ≪≫ η) ≪≫ (γ.symm ≪≫ β.symm) := by rw [h2]
      _ = δ ≪≫ η ≪≫ γ.symm ≪≫ β.symm := by simp
  have h4 := congrArg Iso.hom h3
  simpa [α, β, γ, δ, η, eqToIso] using h4

end coh3

section rules

p2m_open "AlgebraicGeometry.Scheme.Modules"

variable {T' T A' : Scheme.{u}}

lemma mapIso_pullbackComp_app {W : Scheme.{u}} (f : T' ⟶ T) (g : T ⟶ W) (h : W ⟶ A') (N : A'.Modules) :
    (Scheme.Modules.pullback f).mapIso (X := (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj N))
      (Y := (Scheme.Modules.pullback (g ≫ h)).obj N) ((pullbackComp g h).app N) =
      (pullbackComp f g).app ((Scheme.Modules.pullback h).obj N) ≪≫ (pullbackComp (f ≫ g) h).app N ≪≫
        eqToIso (by rw [Category.assoc]) ≪≫ ((pullbackComp f (g ≫ h)).app N).symm := by
  have h1 := assoc_app f g h N
  let α : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj N)) ≅
      (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback (g ≫ h)).obj N) :=
    (Scheme.Modules.pullback f).mapIso ((pullbackComp g h).app N)
  let β : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj N)) ≅
      (Scheme.Modules.pullback (f ≫ g)).obj ((Scheme.Modules.pullback h).obj N) :=
    (pullbackComp f g).app ((Scheme.Modules.pullback h).obj N)
  let γ : (Scheme.Modules.pullback (f ≫ g)).obj ((Scheme.Modules.pullback h).obj N) ≅
      (Scheme.Modules.pullback ((f ≫ g) ≫ h)).obj N := (pullbackComp (f ≫ g) h).app N
  let δ : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback (g ≫ h)).obj N) ≅
      (Scheme.Modules.pullback (f ≫ g ≫ h)).obj N := (pullbackComp f (g ≫ h)).app N
  let η : (Scheme.Modules.pullback (f ≫ g ≫ h)).obj N ≅ (Scheme.Modules.pullback ((f ≫ g) ≫ h)).obj N :=
    eqToIso (by rw [Category.assoc])
  have h2 : α.symm ≪≫ β ≪≫ γ = δ ≪≫ η := Iso.ext h1
  have h3 : α = β ≪≫ γ ≪≫ η.symm ≪≫ δ.symm := by
    calc α = α ≪≫ (δ ≪≫ η) ≪≫ (η.symm ≪≫ δ.symm) := by simp
      _ = α ≪≫ (α.symm ≪≫ β ≪≫ γ) ≪≫ (η.symm ≪≫ δ.symm) := by rw [h2]
      _ = β ≪≫ γ ≪≫ η.symm ≪≫ δ.symm := by simp
  have h5 : η.symm = eqToIso (by rw [Category.assoc]) := rfl
  rw [h5] at h3
  exact h3

lemma congr_app_comp {W : Scheme.{u}} {q q' : T ⟶ W} (H : q = q') (ι : W ⟶ A') (N : A'.Modules) :
    (pullbackCongr H).app ((Scheme.Modules.pullback ι).obj N) =
      (pullbackComp q ι).app N ≪≫ eqToIso (by rw [H]) ≪≫ ((pullbackComp q' ι).app N).symm := by
  subst H
  ext : 1
  simp only [pullbackCongr, eqToIso_refl, Iso.trans_hom, Iso.app_hom, Iso.refl_hom, NatTrans.id_app,
    Iso.symm_hom, Iso.app_inv, Category.id_comp]
  exact ((pullbackComp q ι).hom_inv_id_app N).symm

lemma mapIso_congr_app (lam : T' ⟶ T) {q q' : T ⟶ A'} (H : q = q') (N : A'.Modules) :
    (Scheme.Modules.pullback lam).mapIso ((pullbackCongr H).app N) =
      (pullbackComp lam q).app N ≪≫ eqToIso (by rw [H]) ≪≫ ((pullbackComp lam q').app N).symm := by
  subst H
  ext : 1
  simp only [pullbackCongr, eqToIso_refl, Iso.trans_hom, Iso.app_hom, Iso.refl_hom, NatTrans.id_app,
    Iso.symm_hom, Iso.app_inv, Category.id_comp, Functor.mapIso_hom]
  first
    | exact ((pullbackComp lam q).hom_inv_id_app N).symm
    | (erw [CategoryTheory.Functor.map_id]; exact ((pullbackComp lam q).hom_inv_id_app N).symm)

lemma congr_app_eqToIso {q q' : T ⟶ A'} (H : q = q') (N : A'.Modules) :
    (pullbackCongr H).app N = eqToIso (by rw [H]) := by
  subst H; ext : 1; simp [pullbackCongr]

lemma mapIso_mapIso (lam : T' ⟶ T) (p : T ⟶ A') {N N' : A'.Modules} (τ : N ≅ N') :
    (Scheme.Modules.pullback lam).mapIso ((Scheme.Modules.pullback p).mapIso τ) =
      (pullbackComp lam p).app N ≪≫ (Scheme.Modules.pullback (lam ≫ p)).mapIso τ ≪≫ ((pullbackComp lam p).app N').symm := by
  ext : 1
  have := (pullbackComp lam p).hom.naturality τ.hom
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
  rw [← Category.assoc, ← this]
  simp only [Functor.comp_map, Category.assoc]
  first
    | (rw [Iso.hom_inv_id_app, Category.comp_id])
    | (erw [Iso.hom_inv_id_app]; erw [Category.comp_id])

lemma mapIso_pullbackUnitIso (f : T' ⟶ T) (g : T ⟶ A') :
    (Scheme.Modules.pullback f).mapIso (pullbackUnitIso g) =
      (pullbackComp f g).app _ ≪≫ pullbackUnitIso (f ≫ g) ≪≫ (pullbackUnitIso f).symm := by
  have h1 := pullbackComp_inv_app_pullbackUnitIso f g
  let α : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj (SheafOfModules.unit A'.ringCatSheaf)) ≅
      (Scheme.Modules.pullback f).obj (SheafOfModules.unit T.ringCatSheaf) :=
    (Scheme.Modules.pullback f).mapIso (pullbackUnitIso g)
  let β : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj (SheafOfModules.unit A'.ringCatSheaf)) ≅
      (Scheme.Modules.pullback (f ≫ g)).obj (SheafOfModules.unit A'.ringCatSheaf) := (pullbackComp f g).app _
  let γ : (Scheme.Modules.pullback (f ≫ g)).obj (SheafOfModules.unit A'.ringCatSheaf) ≅
      SheafOfModules.unit T'.ringCatSheaf := pullbackUnitIso (f ≫ g)
  let δ : (Scheme.Modules.pullback f).obj (SheafOfModules.unit T.ringCatSheaf) ≅ SheafOfModules.unit T'.ringCatSheaf :=
    pullbackUnitIso f
  have h2 : β.symm ≪≫ α ≪≫ δ = γ := Iso.ext h1
  have h3 : α = β ≪≫ γ ≪≫ δ.symm := by
    calc α = β ≪≫ (β.symm ≪≫ α ≪≫ δ) ≪≫ δ.symm := by simp
      _ = β ≪≫ γ ≪≫ δ.symm := by rw [h2]
  exact h3

end rules

section core

p2m_open "AlgebraicGeometry.Scheme.Modules"

variable {B A Y Y₂ T T₂ : Scheme.{u}} (e : B ⟶ A) (ι : Y ⟶ A)
  (ε : T ⟶ Y) (p : T ⟶ B) (hp : ε ≫ ι = p ≫ e)
  (ε₂ : T₂ ⟶ Y₂) (j : Y₂ ⟶ Y) (lam : T₂ ⟶ T) (hlam : ε₂ ≫ j = lam ≫ ε)
  (hp₂ : ε₂ ≫ j ≫ ι = (lam ≫ p) ≫ e)

noncomputable abbrev triv {T Y : Scheme.{u}} (ε : T ⟶ Y) (ι : Y ⟶ A) (p : T ⟶ B) (hp : ε ≫ ι = p ≫ e)
    (N : A.Modules) (t : (Scheme.Modules.pullback e).obj N ≅ SheafOfModules.unit B.ringCatSheaf) :
    (Scheme.Modules.pullback ε).obj ((Scheme.Modules.pullback ι).obj N) ≅
      SheafOfModules.unit T.ringCatSheaf :=
  (pullbackComp ε ι).app N ≪≫ (pullbackCongr hp).app N ≪≫ ((pullbackComp p e).app N).symm ≪≫
    (Scheme.Modules.pullback p).mapIso t ≪≫ pullbackUnitIso p

include hlam in
lemma core (N : A.Modules) (t : (Scheme.Modules.pullback e).obj N ≅ SheafOfModules.unit B.ringCatSheaf) :
    ((Scheme.Modules.pullback ε₂).mapIso ((pullbackComp j ι).app N)).symm ≪≫
      ((pullbackComp ε₂ j).app ((Scheme.Modules.pullback ι).obj N) ≪≫
        (pullbackCongr hlam).app ((Scheme.Modules.pullback ι).obj N) ≪≫
        ((pullbackComp lam ε).app ((Scheme.Modules.pullback ι).obj N)).symm) ≪≫
      (Scheme.Modules.pullback lam).mapIso (triv e ε ι p hp N t) ≪≫ pullbackUnitIso lam =
    triv e ε₂ (j ≫ ι) (lam ≫ p) hp₂ N t := by
  simp only [Functor.comp_obj, triv, Functor.mapIso_trans, Functor.mapIso_symm, Iso.trans_symm, Iso.symm_symm_eq,
    Iso.trans_assoc,
    mapIso_pullbackComp_app, congr_app_comp hlam, mapIso_congr_app lam hp, congr_app_eqToIso hp₂,
    mapIso_mapIso, mapIso_pullbackUnitIso, Iso.symm_self_id, Iso.self_symm_id, Iso.symm_self_id_assoc,
    Iso.self_symm_id_assoc, Iso.refl_trans, Iso.trans_refl]
  ext : 1
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, eqToHom_trans, eqToHom_trans_assoc,
    Category.assoc]

end core

section more_rules

p2m_open "AlgebraicGeometry.Scheme.Modules"

variable {T A' : Scheme.{u}}

lemma mapIso_congr_nat {q q' : T ⟶ A'} (H : q = q') {N N' : A'.Modules} (ψ : N ≅ N') :
    (Scheme.Modules.pullback q).mapIso ψ =
      (pullbackCongr H).app N ≪≫ (Scheme.Modules.pullback q').mapIso ψ ≪≫ ((pullbackCongr H).app N').symm := by
  subst H
  ext : 1
  simp [pullbackCongr]

lemma congr_app_refl {q : T ⟶ A'} (N : A'.Modules) :
    (pullbackCongr (rfl : q = q)).app N = Iso.refl _ := by
  ext : 1
  simp [pullbackCongr]

end more_rules

end RigCoh

namespace RigCocycle

p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_RiemannForm_exists_cocycle_oneProdTranslation_of_rigidified_of_forall_torsion_nonempty_iso.RigCoh"

section general

variable {X B : Scheme.{u}} (rig : B ⟶ X) (𝓠 : X.Modules)
  (α₀ : (Scheme.Modules.pullback rig).obj 𝓠 ≅ SheafOfModules.unit B.ringCatSheaf)

noncomputable abbrev τ (σ : X ⟶ X) (u : B ⟶ B) (h : rig ≫ σ = u ≫ rig) :
    (Scheme.Modules.pullback rig).obj ((Scheme.Modules.pullback σ).obj 𝓠) ≅ SheafOfModules.unit B.ringCatSheaf :=
  triv rig rig σ u h 𝓠 α₀

def Normalised (σ : X ⟶ X) (u : B ⟶ B) (h : rig ≫ σ = u ≫ rig)
    (ψ : 𝓠 ≅ (Scheme.Modules.pullback σ).obj 𝓠) : Prop :=
  (Scheme.Modules.pullback rig).mapIso ψ ≪≫ τ rig 𝓠 α₀ σ u h = α₀

theorem mapIso_mapIso_eq_of_normalised (σ₁ σ₂ : X ⟶ X) (u₁ u₂ : B ⟶ B)
    (h₁ : rig ≫ σ₁ = u₁ ≫ rig) (h₂ : rig ≫ σ₂ = u₂ ≫ rig)
    (ψ₂ : 𝓠 ≅ (Scheme.Modules.pullback σ₂).obj 𝓠) (hψ₂ : Normalised rig 𝓠 α₀ σ₂ u₂ h₂ ψ₂) :
    (Scheme.Modules.pullback rig).mapIso ((Scheme.Modules.pullback σ₁).mapIso ψ₂) =
      τ rig 𝓠 α₀ σ₁ u₁ h₁ ≪≫
        (triv rig rig σ₁ u₁ h₁ ((Scheme.Modules.pullback σ₂).obj 𝓠) (τ rig 𝓠 α₀ σ₂ u₂ h₂)).symm := by
  have hφ : (Scheme.Modules.pullback rig).mapIso ψ₂ = α₀ ≪≫ (τ rig 𝓠 α₀ σ₂ u₂ h₂).symm := by
    have h' := hψ₂
    unfold Normalised at h'
    calc (Scheme.Modules.pullback rig).mapIso ψ₂
        = ((Scheme.Modules.pullback rig).mapIso ψ₂ ≪≫ τ rig 𝓠 α₀ σ₂ u₂ h₂) ≪≫ (τ rig 𝓠 α₀ σ₂ u₂ h₂).symm := by
          rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
      _ = α₀ ≪≫ (τ rig 𝓠 α₀ σ₂ u₂ h₂).symm := by rw [h']
  exact AlgebraicGeometry.Scheme.Modules.pullback_mapIso_pullback_mapIso_eq_of_pullback_mapIso_eq
    σ₁ rig rig u₁ h₁ 𝓠 ((Scheme.Modules.pullback σ₂).obj 𝓠) α₀ (τ rig 𝓠 α₀ σ₂ u₂ h₂) ψ₂ hφ

theorem mapIso_pullbackComp_app_trans_τ (σ₁ σ₂ : X ⟶ X) (u₁ u₂ : B ⟶ B)
    (h₁ : rig ≫ σ₁ = u₁ ≫ rig) (h₂ : rig ≫ σ₂ = u₂ ≫ rig) (h₁₂ : rig ≫ (σ₁ ≫ σ₂) = (u₁ ≫ u₂) ≫ rig) :
    (Scheme.Modules.pullback rig).mapIso (X := (Scheme.Modules.pullback σ₁).obj ((Scheme.Modules.pullback σ₂).obj 𝓠))
        (Y := (Scheme.Modules.pullback (σ₁ ≫ σ₂)).obj 𝓠) ((pullbackComp σ₁ σ₂).app 𝓠) ≪≫
        τ rig 𝓠 α₀ (σ₁ ≫ σ₂) (u₁ ≫ u₂) h₁₂ =
      triv rig rig σ₁ u₁ h₁ ((Scheme.Modules.pullback σ₂).obj 𝓠) (τ rig 𝓠 α₀ σ₂ u₂ h₂) := by
  simp only [τ, triv, Functor.comp_obj, Functor.mapIso_trans, Functor.mapIso_symm, Iso.trans_symm, Iso.symm_symm_eq,
    Iso.trans_assoc, mapIso_pullbackComp_app, congr_app_comp h₁, mapIso_congr_app u₁ h₂, congr_app_eqToIso h₁₂,
    mapIso_mapIso, mapIso_pullbackUnitIso, Iso.symm_self_id, Iso.self_symm_id, Iso.symm_self_id_assoc,
    Iso.self_symm_id_assoc, Iso.refl_trans, Iso.trans_refl]
  ext : 1
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, eqToIso.hom, eqToIso.inv, eqToHom_trans,
    eqToHom_trans_assoc, Category.assoc, Iso.app_hom, Iso.app_inv, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc]

theorem normalised_trans (σ₁ σ₂ : X ⟶ X) (u₁ u₂ : B ⟶ B)
    (h₁ : rig ≫ σ₁ = u₁ ≫ rig) (h₂ : rig ≫ σ₂ = u₂ ≫ rig) (h₁₂ : rig ≫ (σ₁ ≫ σ₂) = (u₁ ≫ u₂) ≫ rig)
    (ψ₁ : 𝓠 ≅ (Scheme.Modules.pullback σ₁).obj 𝓠) (hψ₁ : Normalised rig 𝓠 α₀ σ₁ u₁ h₁ ψ₁)
    (ψ₂ : 𝓠 ≅ (Scheme.Modules.pullback σ₂).obj 𝓠) (hψ₂ : Normalised rig 𝓠 α₀ σ₂ u₂ h₂ ψ₂) :
    Normalised rig 𝓠 α₀ (σ₁ ≫ σ₂) (u₁ ≫ u₂) h₁₂
      (ψ₁ ≪≫ (Scheme.Modules.pullback σ₁).mapIso ψ₂ ≪≫ (pullbackComp σ₁ σ₂).app 𝓠) := by
  have h' := hψ₁
  unfold Normalised at h' ⊢
  rw [Functor.mapIso_trans, Functor.mapIso_trans, mapIso_mapIso_eq_of_normalised rig 𝓠 α₀ σ₁ σ₂ u₁ u₂ h₁ h₂ ψ₂ hψ₂]
  simp only [Iso.trans_assoc]
  rw [mapIso_pullbackComp_app_trans_τ rig 𝓠 α₀ σ₁ σ₂ u₁ u₂ h₁ h₂ h₁₂, Iso.symm_self_id, Iso.trans_refl]
  exact h'

theorem map_pullbackId_hom_app {Y Z : Scheme.{u}} (f : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullback f).map ((pullbackId Z).hom.app M) =
      (pullbackComp f (𝟙 Z)).hom.app M ≫ eqToHom (by rw [Category.comp_id]; rfl) := by
  have h := NatTrans.congr_app (Scheme.Modules.pseudofunctor_left_unitality f) M
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app, eqToHom_app,
    Category.comp_id] at h
  have h' := congrArg (fun t => (pullbackComp f (𝟙 Z)).hom.app M ≫ t) h
  simp only [Iso.hom_inv_id_app_assoc] at h'
  erw [Category.comp_id] at h'
  exact h'

@[reassoc]
theorem map_pullbackId_inv_app_comp {Y Z : Scheme.{u}} (f : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullback f).map ((pullbackId Z).inv.app M) ≫ (pullbackComp f (𝟙 Z)).hom.app M =
      eqToHom (by rw [Category.comp_id]; rfl) := by
  have hI : (Scheme.Modules.pullback f).mapIso ((pullbackId Z).app M) =
      (pullbackComp f (𝟙 Z)).app M ≪≫ eqToIso (by rw [Category.comp_id]; rfl) := Iso.ext (map_pullbackId_hom_app f M)
  have hinv := congrArg Iso.inv hI
  simp only [Functor.mapIso_inv, Iso.trans_inv, Iso.app_inv, eqToIso.inv] at hinv
  have h2 := congrArg (fun t => t ≫ (pullbackComp f (𝟙 Z)).hom.app M) hinv
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] at h2
  exact h2

@[reassoc]
theorem pullbackComp_id_inv_app_comp {Y Z : Scheme.{u}} (f : Y ⟶ Z) (M : Z.Modules) :
    (pullbackComp (𝟙 Y) f).inv.app M ≫ (pullbackId Y).hom.app ((Scheme.Modules.pullback f).obj M) =
      eqToHom (by rw [Category.id_comp]; rfl) := by
  have h := NatTrans.congr_app (Scheme.Modules.pseudofunctor_right_unitality f) M
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, eqToHom_app,
    Category.comp_id] at h
  exact h

@[reassoc]
theorem map_id_eq {Y : Scheme.{u}} {N N' : Y.Modules} (φ : N ⟶ N') :
    (Scheme.Modules.pullback (𝟙 Y)).map φ = (pullbackId Y).hom.app N ≫ φ ≫ (pullbackId Y).inv.app N' := by
  have nat := (pullbackId Y).hom.naturality φ
  have h := congrArg (fun t => t ≫ (pullbackId Y).inv.app N') nat
  simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id] at h
  exact h

theorem pullbackUnitIso_hom_congr {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (h : f = g) :
    (pullbackUnitIso f).hom = eqToHom (by rw [h]) ≫ (pullbackUnitIso g).hom := by
  subst h; simp

theorem pullbackUnitIso_id_hom (Y : Scheme.{u}) :
    (pullbackUnitIso (𝟙 Y)).hom = (pullbackId Y).hom.app (SheafOfModules.unit Y.ringCatSheaf) := by
  haveI : (Scheme.Modules.pullback (𝟙 Y)).Faithful := Functor.Faithful.of_iso (pullbackId Y).symm
  apply (Scheme.Modules.pullback (𝟙 Y)).map_injective
  have h1 := pullbackComp_inv_app_pullbackUnitIso (𝟙 Y) (𝟙 Y)
  have h1' := congrArg (fun t => (pullbackComp (𝟙 Y) (𝟙 Y)).hom.app _ ≫ t) h1
  simp only [Iso.hom_inv_id_app_assoc] at h1'

  rw [pullbackUnitIso_hom_congr (Category.comp_id (𝟙 Y)), ← Category.assoc] at h1'
  have h2 := (cancel_mono (pullbackUnitIso (𝟙 Y)).hom).1 h1'
  have h3 := map_pullbackId_hom_app (𝟙 Y) (SheafOfModules.unit Y.ringCatSheaf)
  exact h2.trans h3.symm

theorem map_comp_pullbackUnitIso_id {Y : Scheme.{u}} {N : Y.Modules} (φ : N ⟶ SheafOfModules.unit Y.ringCatSheaf) :
    (Scheme.Modules.pullback (𝟙 Y)).map φ ≫ (pullbackUnitIso (𝟙 Y)).hom = (pullbackId Y).hom.app N ≫ φ := by
  rw [pullbackUnitIso_id_hom, map_id_eq_assoc]
  erw [Iso.inv_hom_id_app]
  erw [Category.comp_id]

theorem normalised_id (h : rig ≫ 𝟙 X = 𝟙 B ≫ rig) :
    Normalised rig 𝓠 α₀ (𝟙 X) (𝟙 B) h ((pullbackId X).app 𝓠).symm := by
  unfold Normalised
  ext : 1
  simp only [τ, triv, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
    Category.assoc]
  erw [pullbackCongr_hom_app_eq h 𝓠]
  erw [map_comp_pullbackUnitIso_id α₀.hom]
  erw [pullbackComp_id_inv_app_comp_assoc rig 𝓠]
  erw [map_pullbackId_inv_app_comp_assoc rig 𝓠]
  erw [eqToHom_trans_assoc]
  erw [eqToHom_refl]
  erw [Category.id_comp]

theorem normalised_of_eq_id (σ : X ⟶ X) (u : B ⟶ B) (h : rig ≫ σ = u ≫ rig) (e0 : σ = 𝟙 X) (hu : u = 𝟙 B) :
    Normalised rig 𝓠 α₀ σ u h (((pullbackId X).app 𝓠).symm ≪≫ ((pullbackCongr e0).app 𝓠).symm) := by
  subst e0 hu
  rw [congr_app_refl, Iso.refl_symm, Iso.trans_refl]
  exact normalised_id rig 𝓠 α₀ h

theorem normalised_lawAdd (σ₁ σ₂ σ₃ : X ⟶ X) (u₁ u₂ u₃ : B ⟶ B)
    (h₁ : rig ≫ σ₁ = u₁ ≫ rig) (h₂ : rig ≫ σ₂ = u₂ ≫ rig) (h₃ : rig ≫ σ₃ = u₃ ≫ rig)
    (e : σ₃ = σ₁ ≫ σ₂) (hu : u₃ = u₁ ≫ u₂)
    (ψ₁ : 𝓠 ≅ (Scheme.Modules.pullback σ₁).obj 𝓠) (hψ₁ : Normalised rig 𝓠 α₀ σ₁ u₁ h₁ ψ₁)
    (ψ₂ : 𝓠 ≅ (Scheme.Modules.pullback σ₂).obj 𝓠) (hψ₂ : Normalised rig 𝓠 α₀ σ₂ u₂ h₂ ψ₂) :
    Normalised rig 𝓠 α₀ σ₃ u₃ h₃
      (ψ₁ ≪≫ (Scheme.Modules.pullback σ₁).mapIso ψ₂ ≪≫ (pullbackComp σ₁ σ₂).app 𝓠 ≪≫
        ((pullbackCongr e).app 𝓠).symm) := by
  subst e hu
  rw [congr_app_refl, Iso.refl_symm, Iso.trans_refl]
  exact normalised_trans rig 𝓠 α₀ σ₁ σ₂ u₁ u₂ h₁ h₂ h₃ ψ₁ hψ₁ ψ₂ hψ₂

end general

end RigCocycle

namespace RigCocycle

section specific

p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_RiemannForm_exists_cocycle_oneProdTranslation_of_rigidified_of_forall_torsion_nonempty_iso.RigCoh AlgebraicGeometry.RelPicard"

variable {k : Type} [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f) (hc : L.IsCommutative)

noncomputable def ε₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f :=
  toUnitPt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k))

noncomputable abbrev rig : A ⟶ pullback f f := rigSection f f (ε₀ f L hc)

noncomputable abbrev σQ (Q : L.AlgPoints hc k) : pullback f f ⟶ pullback f f :=
  pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))
    (by rw [Category.assoc, translation_over]; exact pullback.condition)

theorem rig_comp_σQ (Q : L.AlgPoints hc k) :
    rig f L hc ≫ σQ f L hc Q = translation f L (RelativeGroupLaw.AlgPoints.toPoint Q) ≫ rig f L hc := by
  apply pullback.hom_ext
  · simp only [rig, rigSection, σQ, Category.assoc, pullback.lift_fst]
    rw [← Category.assoc (translation f L _), translation_over]
  · simp only [rig, rigSection, σQ, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id,
      Category.id_comp]

noncomputable def jA : A ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap k k))) :=
  pullback.lift (𝟙 A) f (by rw [Category.id_comp, specMap_algebraMap_self, Category.comp_id])

theorem rig_eq_comp_sliceAt_zero :
    rig f L hc = jA f ≫ (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)) ≫ (pullbackSymmetry f f).hom) := by
  apply pullback.hom_ext
  · simp only [rig, rigSection, jA, sliceAt, Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    rfl
  · simp only [rig, rigSection, jA, sliceAt, Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]

noncomputable def α₀Of (𝓠 : (pullback f f).Modules)
    (ι₀ : (Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓠) ≅ 𝟙_ _) :
    (Scheme.Modules.pullback (rig f L hc)).obj 𝓠 ≅ SheafOfModules.unit A.ringCatSheaf :=
  (pullbackCongr (rig_eq_comp_sliceAt_zero f L hc)).app 𝓠 ≪≫
    ((pullbackComp (jA f) (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)) ≫
      (pullbackSymmetry f f).hom)).app 𝓠).symm ≪≫
    (Scheme.Modules.pullback (jA f)).mapIso
      (((pullbackComp (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))
        (pullbackSymmetry f f).hom).app 𝓠).symm ≪≫ ι₀) ≪≫
    pullbackUnitIso (jA f)

noncomputable def M₀ (𝓠 : (pullback f f).Modules) (h𝓠 : Scheme.Modules.IsInvertible 𝓠)
    (α₀ : (Scheme.Modules.pullback (rig f L hc)).obj 𝓠 ≅ SheafOfModules.unit A.ringCatSheaf) :
    RigidifiedLineBundle f (ε₀ f L hc) f :=
  { L := 𝓠, isInvertible := h𝓠, rigidified := ⟨α₀⟩ }

noncomputable def Mσ (𝓠 : (pullback f f).Modules) (h𝓠 : Scheme.Modules.IsInvertible 𝓠)
    (α₀ : (Scheme.Modules.pullback (rig f L hc)).obj 𝓠 ≅ SheafOfModules.unit A.ringCatSheaf)
    (σ : pullback f f ⟶ pullback f f) (u : A ⟶ A) (h : rig f L hc ≫ σ = u ≫ rig f L hc) :
    RigidifiedLineBundle f (ε₀ f L hc) f :=
  { L := (Scheme.Modules.pullback σ).obj 𝓠, isInvertible := h𝓠.pullback σ,
    rigidified := ⟨τ (rig f L hc) 𝓠 α₀ σ u h⟩ }

theorem normalised_unique (hA : AbelianSchemePropertyBundle k f) (𝓠 : (pullback f f).Modules)
    (h𝓠 : Scheme.Modules.IsInvertible 𝓠)
    (α₀ : (Scheme.Modules.pullback (rig f L hc)).obj 𝓠 ≅ SheafOfModules.unit A.ringCatSheaf)
    (σ : pullback f f ⟶ pullback f f) (u : A ⟶ A) (h : rig f L hc ≫ σ = u ≫ rig f L hc)
    (φ ψ : 𝓠 ≅ (Scheme.Modules.pullback σ).obj 𝓠)
    (hφ : Normalised (rig f L hc) 𝓠 α₀ σ u h φ) (hψ : Normalised (rig f L hc) 𝓠 α₀ σ u h ψ) : φ = ψ :=
  RigidifiedLineBundle.iso_eq_of_map_pullback_rigSection_comp_eq k f (ε₀ f L hc)
    (fun T _ _ => GoodReductionJacobian.AbelianSchemePropertyBundle.bijective_algebraMap_sections_pullback hA T)
    f (M₀ f L hc 𝓠 h𝓠 α₀) (Mσ f L hc 𝓠 h𝓠 α₀ σ u h) α₀ (τ (rig f L hc) 𝓠 α₀ σ u h) φ ψ hφ hψ

theorem exists_normalised (𝓠 : (pullback f f).Modules) (h𝓠 : Scheme.Modules.IsInvertible 𝓠)
    (α₀ : (Scheme.Modules.pullback (rig f L hc)).obj 𝓠 ≅ SheafOfModules.unit A.ringCatSheaf)
    (σ : pullback f f ⟶ pullback f f) (u : A ⟶ A) (h : rig f L hc ≫ σ = u ≫ rig f L hc)
    (hne : Nonempty (𝓠 ≅ (Scheme.Modules.pullback σ).obj 𝓠)) :
    ∃ ψ : 𝓠 ≅ (Scheme.Modules.pullback σ).obj 𝓠, Normalised (rig f L hc) 𝓠 α₀ σ u h ψ :=
  RigidifiedLineBundle.exists_iso_map_pullback_rigSection_comp_eq k f (ε₀ f L hc) f
    (M₀ f L hc 𝓠 h𝓠 α₀) (Mσ f L hc 𝓠 h𝓠 α₀ σ u h) α₀ (τ (rig f L hc) 𝓠 α₀ σ u h) hne.some

end specific

end RigCocycle

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (n : ℕ)
    (𝓠 : (pullback f f).Modules) (h𝓠 : Scheme.Modules.IsInvertible 𝓠)
    (hrig : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓠) ≅ 𝟙_ _))
    (hinv : ∀ Q : L.AlgPoints hc k, n • Q = 0 →
      Nonempty ((Scheme.Modules.pullback
        (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))
          (by rw [Category.assoc, translation_over]; exact pullback.condition))).obj 𝓠 ≅ 𝓠)) :
    ∃ ψ : ∀ Q : L.AlgPoints hc k, n • Q = 0 →
        (𝓠 ≅ (Scheme.Modules.pullback
          (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))
          (by rw [Category.assoc, translation_over]; exact pullback.condition))).obj 𝓠),
      (∀ (h0 : n • (0 : L.AlgPoints hc k) = 0)
          (e0 : (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))
          (by rw [Category.assoc, translation_over]; exact pullback.condition)) = 𝟙 (pullback f f)),
        ψ 0 h0 = ((Scheme.Modules.pullbackId (pullback f f)).app 𝓠).symm ≪≫ ((Scheme.Modules.pullbackCongr e0).app 𝓠).symm) ∧
      (∀ (P Q : L.AlgPoints hc k) (hP : n • P = 0) (hQ : n • Q = 0) (hPQ : n • (P + Q) = 0)
          (ePQ : (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint (P + Q)))
          (by rw [Category.assoc, translation_over]; exact pullback.condition)) =
            (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint P))
          (by rw [Category.assoc, translation_over]; exact pullback.condition)) ≫
            (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))
          (by rw [Category.assoc, translation_over]; exact pullback.condition))),
        ψ (P + Q) hPQ =
          ψ P hP ≪≫
            (Scheme.Modules.pullback (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint P))
          (by rw [Category.assoc, translation_over]; exact pullback.condition))).mapIso (ψ Q hQ) ≪≫
            (Scheme.Modules.pullbackComp (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint P))
          (by rw [Category.assoc, translation_over]; exact pullback.condition))
              (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))
          (by rw [Category.assoc, translation_over]; exact pullback.condition))).app 𝓠 ≪≫
            ((Scheme.Modules.pullbackCongr ePQ).app 𝓠).symm) := by
  classical
  obtain ⟨ι₀⟩ := hrig

  let T : L.AlgPoints hc k → (A ⟶ A) := fun Q => translation f L (RelativeGroupLaw.AlgPoints.toPoint Q)
  have hT0 : T 0 = 𝟙 A := (translation_zero_and_translation_add k f L hc 0 0).1
  have hTadd : ∀ P Q : L.AlgPoints hc k, T (P + Q) = T P ≫ T Q := fun P Q =>
    (translation_zero_and_translation_add k f L hc P Q).2
  let α₀ := RigCocycle.α₀Of f L hc 𝓠 ι₀
  have hsl : ∀ Q : L.AlgPoints hc k, RigCocycle.rig f L hc ≫ RigCocycle.σQ f L hc Q = T Q ≫ RigCocycle.rig f L hc :=
    fun Q => RigCocycle.rig_comp_σQ f L hc Q

  have hex : ∀ (Q : L.AlgPoints hc k), n • Q = 0 →
      ∃ ψ : 𝓠 ≅ (Scheme.Modules.pullback (RigCocycle.σQ f L hc Q)).obj 𝓠,
        RigCocycle.Normalised (RigCocycle.rig f L hc) 𝓠 α₀ (RigCocycle.σQ f L hc Q) (T Q) (hsl Q) ψ :=
    fun Q hQ => RigCocycle.exists_normalised f L hc 𝓠 h𝓠 α₀ _ _ (hsl Q) ⟨(hinv Q hQ).some.symm⟩
  choose ψ hψ using hex
  refine ⟨ψ, ?_, ?_⟩
  · intro h0 e0
    exact RigCocycle.normalised_unique f L hc hA 𝓠 h𝓠 α₀ _ _ (hsl 0) _ _ (hψ 0 h0)
      (RigCocycle.normalised_of_eq_id (RigCocycle.rig f L hc) 𝓠 α₀ _ _ (hsl 0) e0 hT0)
  · intro P Q hP hQ hPQ ePQ
    exact RigCocycle.normalised_unique f L hc hA 𝓠 h𝓠 α₀ _ _ (hsl (P + Q)) _ _ (hψ (P + Q) hPQ)
      (RigCocycle.normalised_lawAdd (RigCocycle.rig f L hc) 𝓠 α₀ _ _ _ _ _ _ (hsl P) (hsl Q) (hsl (P + Q))
        ePQ (hTadd P Q) (ψ P hP) (hψ P hP) (ψ Q hQ) (hψ Q hQ))
end S_AlgebraicGeometry_RiemannForm_exists_cocycle_oneProdTranslation_of_rigidified_of_forall_torsion_nonempty_iso
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.RiemannForm.exists_cocycle_oneProdTranslation_of_rigidified_of_forall_torsion_nonempty_iso
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (n : ℕ)
    (𝓠 : (pullback f f).Modules) (h𝓠 : Scheme.Modules.IsInvertible 𝓠)
    (hrig : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓠) ≅ 𝟙_ _))
    (hinv : ∀ Q : L.AlgPoints hc k, n • Q = 0 →
      Nonempty ((Scheme.Modules.pullback
        (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))
          (by rw [Category.assoc, translation_over]; exact pullback.condition))).obj 𝓠 ≅ 𝓠)) :
    ∃ ψ : ∀ Q : L.AlgPoints hc k, n • Q = 0 →
        (𝓠 ≅ (Scheme.Modules.pullback
          (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))
          (by rw [Category.assoc, translation_over]; exact pullback.condition))).obj 𝓠),
      (∀ (h0 : n • (0 : L.AlgPoints hc k) = 0)
          (e0 : (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))
          (by rw [Category.assoc, translation_over]; exact pullback.condition)) = 𝟙 (pullback f f)),
        ψ 0 h0 = ((Scheme.Modules.pullbackId (pullback f f)).app 𝓠).symm ≪≫ ((Scheme.Modules.pullbackCongr e0).app 𝓠).symm) ∧
      (∀ (P Q : L.AlgPoints hc k) (hP : n • P = 0) (hQ : n • Q = 0) (hPQ : n • (P + Q) = 0)
          (ePQ : (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint (P + Q)))
          (by rw [Category.assoc, translation_over]; exact pullback.condition)) =
            (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint P))
          (by rw [Category.assoc, translation_over]; exact pullback.condition)) ≫
            (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))
          (by rw [Category.assoc, translation_over]; exact pullback.condition))),
        ψ (P + Q) hPQ =
          ψ P hP ≪≫
            (Scheme.Modules.pullback (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint P))
          (by rw [Category.assoc, translation_over]; exact pullback.condition))).mapIso (ψ Q hQ) ≪≫
            (Scheme.Modules.pullbackComp (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint P))
          (by rw [Category.assoc, translation_over]; exact pullback.condition))
              (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))
          (by rw [Category.assoc, translation_over]; exact pullback.condition))).app 𝓠 ≪≫
            ((Scheme.Modules.pullbackCongr ePQ).app 𝓠).symm) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RiemannForm_exists_cocycle_oneProdTranslation_of_rigidified_of_forall_torsion_nonempty_iso.solution
end
section

namespace FermatProofs.S_AlgebraicGeometry_RiemannForm_exists_isInvertible_pullback_oneProdNsmul_iso_of_forall_torsion_pullback_oneProdTranslation_iso
attribute [-instance] int_three_isPrime int_bot_isPrime instTopologicallyFGOfFiniteType MvFormalGroup.instIsCommAddMv CerednikDrinfeld.BruhatTits.instGraphActionGLTree CerednikDrinfeld.BruhatTits.instMulActionGLVertex CerednikDrinfeld.BruhatTits.instGraphActionPGLTree CerednikDrinfeld.BruhatTits.instMulActionPGLVertex CerednikDrinfeld.Mumford.dartAction CerednikDrinfeld.FormalODModule.isComm MvFormalGroup.Hom.instNeg MvFormalGroup.End.instAddCommGroup MvFormalGroup.Hom.instAddCommGroup MvFormalGroup.End.instRing MvFormalGroup.End.instMonoid MvFormalGroup.End.instSemiring MvFormalGroup.End.instAddCommMonoid MvFormalGroup.Hom.instZero MvFormalGroup.Hom.instAdd MvFormalGroup.Hom.instAddCommMonoid CerednikDrinfeld.ShimuraCurveModel.instFieldComplex CerednikDrinfeld.ShimuraCurveModel.isCurveOverC CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeF CerednikDrinfeld.ShimuraCurveModel.instFieldF CerednikDrinfeld.ShimuraCurveModel.instAlgebraGeometric CerednikDrinfeld.ShimuraCurveModel.instAlgebraOverComplex CerednikDrinfeld.ShimuraCurveModel.instFieldGeometric CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeC CerednikDrinfeld.ShimuraCurveModel.instFiniteTors CerednikDrinfeld.ShimuraCurveModel.isCurveOverF CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeBar CerednikDrinfeld.ShimuraCurveModel.isCurveOverBar CerednikDrinfeld.ShimuraCurveModel.instAlgebraF IsDedekindDomain.HeightOneSpectrum.instAlgebraRatAdicCompletion IsDedekindDomain.HeightOneSpectrum.instModuleRatAdicCompletion AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring
attribute [-instance] AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue CerednikDrinfeld.TwoPlaceTorsionDatum.instAddCommGroup CerednikDrinfeld.TwoPlaceTorsionDatum.instFinite CerednikDrinfeld.JPrimeTorsionDatum.instAddCommGroup CerednikDrinfeld.JPrimeTorsionDatum.instFinite TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower
attribute [-instance] CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app Algebra.DescentCofaces.i₁_apply Algebra.DescentCofaces.i₂_apply Algebra.DescentCofaces.c₁₂_tmul Algebra.DescentCofaces.c₂₃_tmul Algebra.DescentCofaces.c₁₃_tmul MvFormalGroup.mk.injEq MvFormalGroup.nthSeries_zero MvFormalGroup.Hom.mk.sizeOf_spec MvFormalGroup.Hom.mk.injEq MvFormalGroup.mk.sizeOf_spec AlgebraicGeometry.Scheme.nilpPoints_map_val LT.LatticeTree.IntegralAut.refl_toField LT.LatticeTree.vecPair_one LT.LatticeTree.IntegralAut.mk.sizeOf_spec LT.LatticeTree.galVec_refl LT.LatticeTree.mulVecPair_zero LT.LatticeTree.galVec_apply LT.LatticeTree.vecPair_zero LT.LatticeTree.IntegralAut.refl_toBase LT.LatticeTree.scalarGL_coe LT.LatticeTree.IntegralAut.mk.injEq LT.LatticeTree.IntegralAut.comp_toBase_apply LT.LatticeTree.IntegralAut.unitMap_coe LT.LatticeTree.latticeGal_refl LT.LatticeTree.gammaZero_coe LT.LatticeTree.Vertex.act_mk LT.LatticeTree.Vertex.galAct_mk LT.LatticeTree.twoAdicTransvection_coe LT.LatticeTree.mulVecPair_one
attribute [-simp] LT.LatticeTree.diagSnd_coe LT.LatticeTree.unitOfNeZero_coe LT.LatticeTree.IntegralAut.comp_toField_apply LT.LatticeTree.mulVecLinR_apply CerednikDrinfeld.BruhatTits.vertPermHom_apply CerednikDrinfeld.BruhatTits.gl_smul_mk CerednikDrinfeld.BruhatTits.projGenLinGroup_mk_smul_vertex CerednikDrinfeld.HeckeData.mk.sizeOf_spec CerednikDrinfeld.Matching.mk.injEq CerednikDrinfeld.DegeneracyData.mk.sizeOf_spec CerednikDrinfeld.DegeneracyData.mk.injEq CerednikDrinfeld.ribbonGram_apply CerednikDrinfeld.HeckeData.mk.injEq CerednikDrinfeld.Matching.mk.sizeOf_spec ModularCurve.widthPairing_apply ModularCurve.gramMap_apply ModularCurve.degreeOn_apply CerednikDrinfeld.SpecialFormal.Rigidified.mk.injEq CerednikDrinfeld.FormalODModule.actRingHom_apply CerednikDrinfeld.SpecialFormalODModule.mk.sizeOf_spec CerednikDrinfeld.FormalODModule.Hom.mk.injEq CerednikDrinfeld.FormalODModule.map_id CerednikDrinfeld.SpecialFormal.Series.map_id CerednikDrinfeld.SpecialFormal.Rigidified.mk.sizeOf_spec CerednikDrinfeld.SpecialFormal.ModuliPackage.twist_obj CerednikDrinfeld.SpecialFormalODModule.mk.injEq CerednikDrinfeld.FormalODModule.map_varpi CerednikDrinfeld.FormalODModule.map_act CerednikDrinfeld.SpecialFormal.ModuliPackage.mk.injEq CerednikDrinfeld.FormalODModule.mk.injEq CerednikDrinfeld.FormalODModule.Hom.mk.sizeOf_spec CerednikDrinfeld.SpecialFormal.ModuliPackage.mk.sizeOf_spec CerednikDrinfeld.FormalODModule.map_F CerednikDrinfeld.SpecialFormal.Rigidified.map_n CerednikDrinfeld.SpecialFormal.Rigidified.map_ρ CerednikDrinfeld.SpecialFormal.IsLawHom.toHom_toPowerSeries CerednikDrinfeld.SpecialFormal.Series.map_ringHom_id CerednikDrinfeld.FormalODModule.actEnd_toPowerSeries CerednikDrinfeld.SpecialFormal.Rigidified.map_X CerednikDrinfeld.FormalODModule.varpiEnd_toPowerSeries
attribute [-simp] CerednikDrinfeld.FormalODModule.mk.sizeOf_spec MvFormalGroup.Hom.toPowerSeries_sub MvFormalGroup.linearPartHom_intCast MvFormalGroup.constantCoeff_negSeries MvFormalGroup.toPowerSeries_invHom MvFormalGroup.linearPartHom_neg MvFormalGroup.End.toPowerSeries_sub MvFormalGroup.End.toPowerSeries_neg MvFormalGroup.constantCoeff_invSeries MvFormalGroup.negApprox_zero MvFormalGroup.Hom.toPowerSeries_neg MvFormalGroup.Hom.toPowerSeries_neg' MvFormalGroup.linearPartHom_apply MvFormalGroup.linearPart_zero MvFormalGroup.linearPart_X MvFormalGroup.End.toPowerSeries_mul MvFormalGroup.Hom.toPowerSeries_add MvFormalGroup.End.toPowerSeries_add MvFormalGroup.End.toPowerSeries_one MvFormalGroup.End.toPowerSeries_zero MvFormalGroup.Hom.toPowerSeries_zero MvFormalGroup.linearPartHom_natCast MvFormalGroup.Hom.toPowerSeries_zero' MvFormalGroup.End.toPowerSeries_natCast CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.injEq CerednikDrinfeld.QM.mapPt_coe CerednikDrinfeld.QM.FakeEllipticCurve.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.mk.injEq CerednikDrinfeld.ShimuraCurveModel.coe_torsionHecke_apply CerednikDrinfeld.ShimuraCurveModel.galJ_apply CerednikDrinfeld.ShimuraCurveModel.heckeGenJ_apply CerednikDrinfeld.ShimuraCurveModel.coe_torsionGal_apply CerednikDrinfeld.ShimuraCurveModel.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.signTwist_heckeGen CerednikDrinfeld.ShimuraCurveModel.coe_restrictTors_apply Submodule.finiteAdeleEvalAt_tmul Submodule.val_finiteIdeleDiagonal_apply QuaternionAlgebra.reducedNorm_coe
attribute [-simp] QuaternionAlgebra.reducedNorm_one₂ QuaternionAlgebra.reducedTrace_mk QuaternionAlgebra.reducedNorm_mk QuaternionAlgebra.reducedNorm_neg QuaternionAlgebra.reducedNorm_zero₅ QuaternionAlgebra.reducedNorm_star ModularCurve.UniformizedHeckeCurve.mk.sizeOf_spec ModularCurve.UniformizedHeckeCurve.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.sizeOf_spec ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul
attribute [-simp] AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul CerednikDrinfeld.TwoPlaceTorsionDatum.snd_T CerednikDrinfeld.TwoPlaceTorsionDatum.snd_toric CerednikDrinfeld.TwoPlaceTorsionDatum.mk.injEq CerednikDrinfeld.TwoPlaceTorsionDatum.fst_T CerednikDrinfeld.TwoPlaceTorsionDatum.mk.sizeOf_spec CerednikDrinfeld.TwoPlaceTorsionDatum.fst_D CerednikDrinfeld.TwoPlaceTorsionDatum.snd_D CerednikDrinfeld.TwoPlaceTorsionDatum.fst_toric ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply
attribute [-simp] ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd GoodReductionJacobian.BareDeformation.mk.sizeOf_spec GoodReductionJacobian.BareDeformation.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of
attribute [-simp] IsDirectLimit.Equiv_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc

set_option autoImplicit false

universe u v

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation"

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (𝓠 : (pullback f f).Modules) (h𝓠 : Scheme.Modules.IsInvertible 𝓠)
    (hrig : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓠) ≅ 𝟙_ _))
    (hinv : ∀ Q : L.AlgPoints hc k, ℓ • Q = 0 →
      Nonempty ((Scheme.Modules.pullback
        (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))
          (by rw [Category.assoc, translation_over]; exact pullback.condition))).obj 𝓠 ≅ 𝓠)) :
    ∃ 𝓟 : (pullback f f).Modules, Scheme.Modules.IsInvertible 𝓟 ∧
      Nonempty ((Scheme.Modules.pullback (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ L.schemeNsmul ℓ)
          (by rw [Category.assoc, RelativeGroupLaw.schemeNsmul_over]; exact pullback.condition))).obj 𝓟 ≅ 𝓠) := by
  classical

  have hunit : IsUnit (ℓ : k) := isUnit_iff_ne_zero.2 hℓ
  obtain ⟨hfin, hflat⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.isFinite_and_flat_schemeNsmul_of_isUnit L hA (fun t x y => hc t x y) ℓ hunit
  haveI := hfin
  haveI := hflat
  haveI : Smooth f := hA.smooth
  let s₀ : ↥(Spec (CommRingCat.of k)) := IsLocalRing.closedPoint k
  have exists_place_above₆ : f.base ⁻¹' {s₀} = Set.univ := by
    refine Set.eq_univ_of_forall fun a => ?_
    show f.base a = s₀
    exact Subsingleton.elim _ _
  haveI : PreconnectedSpace ↥A := ⟨by rw [← exists_place_above₆]; exact (hA.connectedFibres s₀).isPreconnected⟩
  haveI : Nonempty ↥A := by
    obtain ⟨a, -⟩ := (hA.connectedFibres s₀).nonempty
    exact ⟨a⟩
  haveI : IsIntegral A := AlgebraicGeometry.isIntegral_of_smooth_of_preconnectedSpace f
  haveI : Surjective (L.schemeNsmul ℓ) :=
    GoodReductionJacobian.RelativeGroupLaw.surjective_schemeNsmul_of_flat_of_field L hc ℓ

  set q : pullback f f ⟶ pullback f f := pullback.lift (pullback.fst f f) (pullback.snd f f ≫ L.schemeNsmul ℓ)
      (by rw [Category.assoc, RelativeGroupLaw.schemeNsmul_over]; exact pullback.condition) with hqdef
  have hq_fst : q ≫ pullback.fst f f = pullback.fst f f := by rw [hqdef]; exact pullback.lift_fst _ _ _
  have hq_snd : q ≫ pullback.snd f f = pullback.snd f f ≫ L.schemeNsmul ℓ := by rw [hqdef]; exact pullback.lift_snd _ _ _
  have sq : IsPullback q (pullback.snd f f) (pullback.snd f f) (L.schemeNsmul ℓ) := by
    refine IsPullback.of_right ?_ hq_snd (IsPullback.of_hasPullback f f)
    rw [hq_fst, RelativeGroupLaw.schemeNsmul_over]
    exact IsPullback.of_hasPullback f f
  haveI : IsFinite q := MorphismProperty.of_isPullback sq.flip hfin
  haveI : Flat q := MorphismProperty.of_isPullback sq.flip hflat
  haveI : Surjective q := MorphismProperty.of_isPullback sq.flip inferInstance

  let Hn : AddSubgroup (L.AlgPoints hc k) :=
    { carrier := {P | ℓ • P = 0}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [smul_add, ha, hb, add_zero]
      zero_mem' := by simp
      neg_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha ⊢
        rw [smul_neg, ha, neg_zero] }
  let σ : ↥Hn → (pullback f f ⟶ pullback f f) := fun P =>
    pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint (P : L.AlgPoints hc k)))
      (by rw [Category.assoc, translation_over]; exact pullback.condition)
  have hσ_fst : ∀ P, σ P ≫ pullback.fst f f = pullback.fst f f := fun P => pullback.lift_fst _ _ _
  have hσ_snd : ∀ P, σ P ≫ pullback.snd f f =
      pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint (P : L.AlgPoints hc k)) :=
    fun P => pullback.lift_snd _ _ _
  have hσ0 : σ 0 = 𝟙 (pullback f f) := by
    apply pullback.hom_ext
    · rw [hσ_fst, Category.id_comp]
    · rw [hσ_snd, Category.id_comp]
      change pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)) = _
      rw [translation_toPoint_zero, Category.comp_id]
  have hσadd : ∀ P Q : ↥Hn, σ (P + Q) = σ P ≫ σ Q := by
    intro P Q
    apply pullback.hom_ext
    · rw [hσ_fst, Category.assoc, hσ_fst, hσ_fst]
    · rw [hσ_snd, Category.assoc, hσ_snd, ← Category.assoc, hσ_snd, Category.assoc]
      change pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint ((P : L.AlgPoints hc k) + (Q : L.AlgPoints hc k))) = _
      rw [translation_toPoint_add]

  obtain ⟨ψ, hψ0, hψadd⟩ :=
    AlgebraicGeometry.RiemannForm.exists_cocycle_oneProdTranslation_of_rigidified_of_forall_torsion_nonempty_iso
      k f L hc hA g hdim ℓ 𝓠 h𝓠 hrig hinv

  have hfree : ∀ ⦃Z : Scheme.{0}⦄ (v : Z ⟶ pullback f f) (P : ↥Hn), Nonempty ↥Z → v ≫ σ P = v → P = 0 := by
    intro Z v P hZ hv
    have h1 : (v ≫ pullback.snd f f) ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint (P : L.AlgPoints hc k)) =
        v ≫ pullback.snd f f := by
      rw [Category.assoc, ← hσ_snd, ← Category.assoc, hv]
    have := AlgebraicGeometry.RiemannForm.eq_zero_of_comp_translation_eq_of_nonempty k f L hc hZ _ _ h1
    exact Subtype.ext this
  have hsplit : ∀ ⦃Z : Scheme.{0}⦄ (g₁ g₂ : Z ⟶ pullback f f), g₁ ≫ q = g₂ ≫ q →
      ∃ U : ↥Hn → Z.Opens, ⨆ P, U P = ⊤ ∧ ∀ P, (U P).ι ≫ g₂ = (U P).ι ≫ g₁ ≫ σ P := by
    intro Z g₁ g₂ h
    have h1 : g₁ ≫ pullback.fst f f = g₂ ≫ pullback.fst f f := by
      rw [← hq_fst, ← Category.assoc, h, Category.assoc]
    have h2 : (g₁ ≫ pullback.snd f f) ≫ L.schemeNsmul ℓ = (g₂ ≫ pullback.snd f f) ≫ L.schemeNsmul ℓ := by
      rw [Category.assoc, ← hq_snd, ← Category.assoc, h, Category.assoc, hq_snd, Category.assoc]
    obtain ⟨U, hU, hUP⟩ :=
      GoodReductionJacobian.AbelianSchemePropertyBundle.exists_iSup_eq_top_iota_comp_eq_iota_comp_comp_translation_of_comp_schemeNsmul_eq
        k f L hc hA g hdim ℓ hℓ (g₁ ≫ pullback.snd f f) (g₂ ≫ pullback.snd f f) h2
    refine ⟨fun P => U ⟨P.1, P.2⟩, ?_, ?_⟩
    · refine le_antisymm le_top ?_
      rw [← hU]
      exact iSup_le fun P => le_iSup_of_le (⟨P.1, P.2⟩ : ↥Hn) le_rfl
    · intro P
      dsimp only
      apply pullback.hom_ext
      · simp only [Category.assoc, hσ_fst]
        rw [h1]
      · simp only [Category.assoc, hσ_snd]
        have := hUP ⟨P.1, P.2⟩
        simp only [Category.assoc] at this
        exact this

  obtain ⟨D, hD⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_descentData_obj_eq_of_cocycle_of_free_of_split
      q (↥Hn) σ hσ0 hσadd hfree hsplit 𝓠 (fun P => ψ (P : L.AlgPoints hc k) P.2)
      (hψ0 Hn.zero_mem hσ0) (fun P Q => hψadd _ _ P.2 Q.2 (P + Q).2 (hσadd P Q))

  obtain ⟨𝓟, h𝓟, ⟨e⟩⟩ :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_iso_toDescentData_of_isAffineHom_of_flat_of_surjective
      q D (fun i => by rw [hD i]; exact h𝓠)
  refine ⟨𝓟, h𝓟, ⟨?_⟩⟩
  have h₁ := congrArg (fun φ => Pseudofunctor.DescentData.Hom.hom φ ()) e.hom_inv_id
  have h₂ := congrArg (fun φ => Pseudofunctor.DescentData.Hom.hom φ ()) e.inv_hom_id
  simp only [Pseudofunctor.DescentData.comp_hom, Pseudofunctor.DescentData.id_hom] at h₁ h₂
  have e₁ : (Scheme.Modules.pullback q).obj 𝓟 ≅ D.obj () := ⟨(e.hom).hom (), (e.inv).hom (), h₁, h₂⟩
  exact e₁ ≪≫ eqToIso (hD ())
end S_AlgebraicGeometry_RiemannForm_exists_isInvertible_pullback_oneProdNsmul_iso_of_forall_torsion_pullback_oneProdTranslation_iso
end FermatProofs
end
section
attribute [-instance] CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_homMk int_three_isPrime int_bot_isPrime instTopologicallyFGOfFiniteType MvFormalGroup.instIsCommAddMv CerednikDrinfeld.BruhatTits.instGraphActionGLTree CerednikDrinfeld.BruhatTits.instMulActionGLVertex CerednikDrinfeld.BruhatTits.instGraphActionPGLTree CerednikDrinfeld.BruhatTits.instMulActionPGLVertex CerednikDrinfeld.Mumford.dartAction CerednikDrinfeld.FormalODModule.isComm MvFormalGroup.Hom.instNeg MvFormalGroup.End.instAddCommGroup MvFormalGroup.Hom.instAddCommGroup MvFormalGroup.End.instRing MvFormalGroup.End.instMonoid MvFormalGroup.End.instSemiring MvFormalGroup.End.instAddCommMonoid MvFormalGroup.Hom.instZero MvFormalGroup.Hom.instAdd MvFormalGroup.Hom.instAddCommMonoid CerednikDrinfeld.ShimuraCurveModel.instFieldComplex CerednikDrinfeld.ShimuraCurveModel.isCurveOverC CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeF CerednikDrinfeld.ShimuraCurveModel.instFieldF CerednikDrinfeld.ShimuraCurveModel.instAlgebraGeometric CerednikDrinfeld.ShimuraCurveModel.instAlgebraOverComplex CerednikDrinfeld.ShimuraCurveModel.instFieldGeometric CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeC CerednikDrinfeld.ShimuraCurveModel.instFiniteTors CerednikDrinfeld.ShimuraCurveModel.isCurveOverF CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeBar CerednikDrinfeld.ShimuraCurveModel.isCurveOverBar CerednikDrinfeld.ShimuraCurveModel.instAlgebraF IsDedekindDomain.HeightOneSpectrum.instAlgebraRatAdicCompletion IsDedekindDomain.HeightOneSpectrum.instModuleRatAdicCompletion AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
attribute [-instance] AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue CerednikDrinfeld.TwoPlaceTorsionDatum.instAddCommGroup CerednikDrinfeld.TwoPlaceTorsionDatum.instFinite CerednikDrinfeld.JPrimeTorsionDatum.instAddCommGroup CerednikDrinfeld.JPrimeTorsionDatum.instFinite TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing
attribute [-instance] TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.Scheme.Modules.fibration_map_toFunctor CategoryTheory.Pseudofunctor.CoGrothendieck.homMk_base CategoryTheory.Pseudofunctor.CoGrothendieck.isoMk_hom AlgebraicGeometry.RiemannForm.thetaGroup.pt_liftOfIso AlgebraicGeometry.RiemannForm.modulePair_fiber AlgebraicGeometry.RiemannForm.pt_levelLift AlgebraicGeometry.RiemannForm.modulePair_base AlgebraicGeometry.RiemannForm.thetaGroup.pt_apply AlgebraicGeometry.RiemannForm.translationIso_hom AlgebraicGeometry.Scheme.Modules.fibration_obj CategoryTheory.Pseudofunctor.CoGrothendieck.homMk_fiber GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app Algebra.DescentCofaces.i₁_apply Algebra.DescentCofaces.i₂_apply Algebra.DescentCofaces.c₁₂_tmul Algebra.DescentCofaces.c₂₃_tmul Algebra.DescentCofaces.c₁₃_tmul MvFormalGroup.mk.injEq MvFormalGroup.nthSeries_zero MvFormalGroup.Hom.mk.sizeOf_spec MvFormalGroup.Hom.mk.injEq MvFormalGroup.mk.sizeOf_spec AlgebraicGeometry.Scheme.nilpPoints_map_val LT.LatticeTree.IntegralAut.refl_toField LT.LatticeTree.vecPair_one LT.LatticeTree.IntegralAut.mk.sizeOf_spec LT.LatticeTree.galVec_refl LT.LatticeTree.mulVecPair_zero LT.LatticeTree.galVec_apply LT.LatticeTree.vecPair_zero
attribute [-simp] LT.LatticeTree.IntegralAut.refl_toBase LT.LatticeTree.scalarGL_coe LT.LatticeTree.IntegralAut.mk.injEq LT.LatticeTree.IntegralAut.comp_toBase_apply LT.LatticeTree.IntegralAut.unitMap_coe LT.LatticeTree.latticeGal_refl LT.LatticeTree.gammaZero_coe LT.LatticeTree.Vertex.act_mk LT.LatticeTree.Vertex.galAct_mk LT.LatticeTree.twoAdicTransvection_coe LT.LatticeTree.mulVecPair_one LT.LatticeTree.diagSnd_coe LT.LatticeTree.unitOfNeZero_coe LT.LatticeTree.IntegralAut.comp_toField_apply LT.LatticeTree.mulVecLinR_apply CerednikDrinfeld.BruhatTits.vertPermHom_apply CerednikDrinfeld.BruhatTits.gl_smul_mk CerednikDrinfeld.BruhatTits.projGenLinGroup_mk_smul_vertex CerednikDrinfeld.HeckeData.mk.sizeOf_spec CerednikDrinfeld.Matching.mk.injEq CerednikDrinfeld.DegeneracyData.mk.sizeOf_spec CerednikDrinfeld.DegeneracyData.mk.injEq CerednikDrinfeld.ribbonGram_apply CerednikDrinfeld.HeckeData.mk.injEq CerednikDrinfeld.Matching.mk.sizeOf_spec ModularCurve.widthPairing_apply ModularCurve.gramMap_apply ModularCurve.degreeOn_apply CerednikDrinfeld.SpecialFormal.Rigidified.mk.injEq CerednikDrinfeld.FormalODModule.actRingHom_apply CerednikDrinfeld.SpecialFormalODModule.mk.sizeOf_spec CerednikDrinfeld.FormalODModule.Hom.mk.injEq CerednikDrinfeld.FormalODModule.map_id CerednikDrinfeld.SpecialFormal.Series.map_id CerednikDrinfeld.SpecialFormal.Rigidified.mk.sizeOf_spec CerednikDrinfeld.SpecialFormal.ModuliPackage.twist_obj CerednikDrinfeld.SpecialFormalODModule.mk.injEq CerednikDrinfeld.FormalODModule.map_varpi CerednikDrinfeld.FormalODModule.map_act CerednikDrinfeld.SpecialFormal.ModuliPackage.mk.injEq
attribute [-simp] CerednikDrinfeld.FormalODModule.mk.injEq CerednikDrinfeld.FormalODModule.Hom.mk.sizeOf_spec CerednikDrinfeld.SpecialFormal.ModuliPackage.mk.sizeOf_spec CerednikDrinfeld.FormalODModule.map_F CerednikDrinfeld.SpecialFormal.Rigidified.map_n CerednikDrinfeld.SpecialFormal.Rigidified.map_ρ CerednikDrinfeld.SpecialFormal.IsLawHom.toHom_toPowerSeries CerednikDrinfeld.SpecialFormal.Series.map_ringHom_id CerednikDrinfeld.FormalODModule.actEnd_toPowerSeries CerednikDrinfeld.SpecialFormal.Rigidified.map_X CerednikDrinfeld.FormalODModule.varpiEnd_toPowerSeries CerednikDrinfeld.FormalODModule.mk.sizeOf_spec MvFormalGroup.Hom.toPowerSeries_sub MvFormalGroup.linearPartHom_intCast MvFormalGroup.constantCoeff_negSeries MvFormalGroup.toPowerSeries_invHom MvFormalGroup.linearPartHom_neg MvFormalGroup.End.toPowerSeries_sub MvFormalGroup.End.toPowerSeries_neg MvFormalGroup.constantCoeff_invSeries MvFormalGroup.negApprox_zero MvFormalGroup.Hom.toPowerSeries_neg MvFormalGroup.Hom.toPowerSeries_neg' MvFormalGroup.linearPartHom_apply MvFormalGroup.linearPart_zero MvFormalGroup.linearPart_X MvFormalGroup.End.toPowerSeries_mul MvFormalGroup.Hom.toPowerSeries_add MvFormalGroup.End.toPowerSeries_add MvFormalGroup.End.toPowerSeries_one MvFormalGroup.End.toPowerSeries_zero MvFormalGroup.Hom.toPowerSeries_zero MvFormalGroup.linearPartHom_natCast MvFormalGroup.Hom.toPowerSeries_zero' MvFormalGroup.End.toPowerSeries_natCast CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.injEq CerednikDrinfeld.QM.mapPt_coe CerednikDrinfeld.QM.FakeEllipticCurve.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.sizeOf_spec
attribute [-simp] CerednikDrinfeld.ShimuraCurveModel.mk.injEq CerednikDrinfeld.ShimuraCurveModel.coe_torsionHecke_apply CerednikDrinfeld.ShimuraCurveModel.galJ_apply CerednikDrinfeld.ShimuraCurveModel.heckeGenJ_apply CerednikDrinfeld.ShimuraCurveModel.coe_torsionGal_apply CerednikDrinfeld.ShimuraCurveModel.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.signTwist_heckeGen CerednikDrinfeld.ShimuraCurveModel.coe_restrictTors_apply Submodule.finiteAdeleEvalAt_tmul Submodule.val_finiteIdeleDiagonal_apply QuaternionAlgebra.reducedNorm_coe QuaternionAlgebra.reducedNorm_one₂ QuaternionAlgebra.reducedTrace_mk QuaternionAlgebra.reducedNorm_mk QuaternionAlgebra.reducedNorm_neg QuaternionAlgebra.reducedNorm_zero₅ QuaternionAlgebra.reducedNorm_star ModularCurve.UniformizedHeckeCurve.mk.sizeOf_spec ModularCurve.UniformizedHeckeCurve.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.sizeOf_spec ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single
attribute [-simp] AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul
attribute [-simp] AlgebraicCurve.SemilinearAut.toRingAut_mul CerednikDrinfeld.TwoPlaceTorsionDatum.snd_T CerednikDrinfeld.TwoPlaceTorsionDatum.snd_toric CerednikDrinfeld.TwoPlaceTorsionDatum.mk.injEq CerednikDrinfeld.TwoPlaceTorsionDatum.fst_T CerednikDrinfeld.TwoPlaceTorsionDatum.mk.sizeOf_spec CerednikDrinfeld.TwoPlaceTorsionDatum.fst_D CerednikDrinfeld.TwoPlaceTorsionDatum.snd_D CerednikDrinfeld.TwoPlaceTorsionDatum.fst_toric ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd GoodReductionJacobian.BareDeformation.mk.sizeOf_spec GoodReductionJacobian.BareDeformation.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.RiemannForm.exists_isInvertible_pullback_oneProdNsmul_iso_of_forall_torsion_pullback_oneProdTranslation_iso
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (𝓠 : (pullback f f).Modules) (h𝓠 : Scheme.Modules.IsInvertible 𝓠)
    (hrig : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓠) ≅ 𝟙_ _))
    (hinv : ∀ Q : L.AlgPoints hc k, ℓ • Q = 0 →
      Nonempty ((Scheme.Modules.pullback
        (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))
          (by rw [Category.assoc, translation_over]; exact pullback.condition))).obj 𝓠 ≅ 𝓠)) :
    ∃ 𝓟 : (pullback f f).Modules, Scheme.Modules.IsInvertible 𝓟 ∧
      Nonempty ((Scheme.Modules.pullback (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ L.schemeNsmul ℓ)
          (by rw [Category.assoc, RelativeGroupLaw.schemeNsmul_over]; exact pullback.condition))).obj 𝓟 ≅ 𝓠) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RiemannForm_exists_isInvertible_pullback_oneProdNsmul_iso_of_forall_torsion_pullback_oneProdTranslation_iso.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RiemannForm_exists_birigidified_pullback_oneProdNsmul_iso_mumfordBundle_of_pullback_oneProdNsmul_iso_mumfordBundle
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation"

namespace BiRigidify

noncomputable def cancelIso {X Y : Scheme.{0}} (p : X ⟶ Y) [IsIso p] {M M' : Y.Modules}
    (e : (Scheme.Modules.pullback p).obj M ≅ (Scheme.Modules.pullback p).obj M') : M ≅ M' :=
  let idIso : ∀ N : Y.Modules, (Scheme.Modules.pullback (inv p)).obj ((Scheme.Modules.pullback p).obj N) ≅ N := fun N =>
    (Scheme.Modules.pullbackComp (inv p) p).app N ≪≫ (Scheme.Modules.pullbackCongr (IsIso.inv_hom_id p)).app N ≪≫
      (Scheme.Modules.pullbackId Y).app N
  (idIso M).symm ≪≫ (Scheme.Modules.pullback (inv p)).mapIso e ≪≫ idIso M'

theorem triv_of_isInvertible_field {k : Type} [Field k] (N : (Spec (CommRingCat.of k)).Modules)
    (hN : Scheme.Modules.IsInvertible N) : Nonempty (N ≅ 𝟙_ (Spec (CommRingCat.of k)).Modules) := by
  obtain ⟨U, hU, ⟨e⟩⟩ := hN.1 default
  have hall : ∀ p : ↥(Spec (CommRingCat.of k)), p ∈ U := fun p => by rw [Subsingleton.elim p default]; exact hU
  let s : Spec (CommRingCat.of k) ⟶ (U : Scheme.{0}) :=
    IsOpenImmersion.lift U.ι (𝟙 _) (by rintro p ⟨q, rfl⟩; rw [Scheme.Opens.range_ι]; exact hall _)
  have hs : s ≫ U.ι = 𝟙 _ := IsOpenImmersion.lift_fac _ _ _
  exact ⟨((Scheme.Modules.pullbackId _).app N).symm ≪≫ ((Scheme.Modules.pullbackCongr hs).app N).symm ≪≫
    ((Scheme.Modules.pullbackComp s U.ι).app N).symm ≪≫ (Scheme.Modules.pullback s).mapIso e ≪≫
    Scheme.Modules.pullbackTensorUnitObjIso s⟩

noncomputable def unit_of_tensor_unit {X : Scheme.{0}} {N M : X.Modules} (d : N ⊗ M ≅ 𝟙_ _) (e : N ≅ 𝟙_ _) : M ≅ 𝟙_ _ :=
  (λ_ M).symm ≪≫ (e.symm ⊗ᵢ Iso.refl M) ≪≫ d

variable {k : Type} [Field k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)

theorem one_comp_schemeNsmul {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (n : ℕ) :
    (L.one t).1 ≫ L.schemeNsmul n = (L.one t).1 := by
  have h := congrArg Subtype.val (L.nsmul_natural f t (L.one t).1 (L.one t).2 n RelativeGroupLaw.idPoint)
  have h1 : schemeHomOverComp (L.one t).1 (L.one t).2 (RelativeGroupLaw.idPoint (f := f)) = L.one t :=
    Subtype.ext (Category.comp_id _)
  rw [h1, L.nsmul_unit] at h
  exact h

end BiRigidify

open BiRigidify in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (ℓ : ℕ)
    (𝓟 : (pullback f f).Modules) (h𝓟 : Scheme.Modules.IsInvertible 𝓟)
    (h : Nonempty ((Scheme.Modules.pullback (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ L.schemeNsmul ℓ)
          (by rw [Category.assoc, RelativeGroupLaw.schemeNsmul_over]; exact pullback.condition))).obj 𝓟 ≅
        mumfordBundle f L 𝓛)) :
    ∃ 𝓟' : (pullback f f).Modules, Scheme.Modules.IsInvertible 𝓟' ∧
      Nonempty ((Scheme.Modules.pullback (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ L.schemeNsmul ℓ)
          (by rw [Category.assoc, RelativeGroupLaw.schemeNsmul_over]; exact pullback.condition))).obj 𝓟' ≅
        mumfordBundle f L 𝓛) ∧
      Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj 𝓟' ≅ 𝟙_ _) ∧
      Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓟') ≅ 𝟙_ _) := by
  classical
  obtain ⟨eπ⟩ := h
  obtain ⟨⟨r1⟩, ⟨r2⟩⟩ := AlgebraicGeometry.Polarisation.nonempty_sliceAt_zero_mumfordBundle_iso_unit_and_swap k f L hc 𝓛 h𝓛

  let Λ := mumfordBundle f L 𝓛
  let z₀ := RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)
  let t := Spec.map (CommRingCat.ofHom (algebraMap k k))
  let z : Spec (CommRingCat.of k) ⟶ A := z₀.1
  have hzf : z ≫ f = t := z₀.2
  have ht : t = 𝟙 _ := specMap_algebraMap_self
  have htc : ∀ {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of k)), g ≫ t = g := fun g => by rw [ht, Category.comp_id]
  haveI : IsIso t := by rw [ht]; infer_instance
  let π : pullback f f ⟶ pullback f f := pullback.lift (pullback.fst f f) (pullback.snd f f ≫ L.schemeNsmul ℓ)
    (by rw [Category.assoc, RelativeGroupLaw.schemeNsmul_over]; exact pullback.condition)
  let σ₀ : pullback f t ⟶ pullback f f := sliceAt f z₀
  let F := pullback.fst f t
  let S := pullback.snd f t
  let flip := (pullbackSymmetry f f).hom
  let p₂ := pullback.snd f f
  let εA : A ⟶ pullback f f := pullback.lift (f ≫ z) (𝟙 A) (by rw [Category.assoc, hzf, htc, Category.id_comp])

  have hz : z ≫ L.schemeNsmul ℓ = z := by
    change (L.one t).1 ≫ L.schemeNsmul ℓ = (L.one t).1
    exact one_comp_schemeNsmul L t ℓ
  have hε : σ₀ ≫ flip = F ≫ εA := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, Category.assoc, pullback.lift_fst]
      change pullback.lift (pullback.fst f t) (pullback.snd f t ≫ z) _ ≫ pullback.snd f f = F ≫ f ≫ z
      rw [pullback.lift_snd, ← Category.assoc, pullback.condition, htc]
    · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, Category.assoc, pullback.lift_snd, Category.comp_id]
      exact pullback.lift_fst _ _ _
  have hεπ : εA ≫ π = L.schemeNsmul ℓ ≫ εA := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc,
        RelativeGroupLaw.schemeNsmul_over]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
        Category.id_comp, Category.comp_id]
  have hσπ : σ₀ ≫ π = σ₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
      change (pullback.lift (pullback.fst f t) (pullback.snd f t ≫ z) _ ≫ pullback.snd f f) ≫ L.schemeNsmul ℓ =
        pullback.lift (pullback.fst f t) (pullback.snd f t ≫ z) _ ≫ pullback.snd f f
      rw [pullback.lift_snd, Category.assoc, hz]
  have hεp₂ : εA ≫ p₂ = 𝟙 A := pullback.lift_snd _ _ _
  have hσp₂ : σ₀ ≫ p₂ = S ≫ z := pullback.lift_snd _ _ _
  have hπp₂ : π ≫ p₂ = p₂ ≫ L.schemeNsmul ℓ := pullback.lift_snd _ _ _

  let N : A.Modules := (Scheme.Modules.pullback εA).obj 𝓟
  have hN : Scheme.Modules.IsInvertible N := h𝓟.pullback _
  let Nv := Scheme.Modules.dual N
  have hNv : Scheme.Modules.IsInvertible Nv := (AlgebraicGeometry.Scheme.Modules.IsInvertible.dual_monoidalV2 hN).1
  obtain ⟨dN⟩ := (AlgebraicGeometry.Scheme.Modules.IsInvertible.dual_monoidalV2 hN).2
  let 𝓟' : (pullback f f).Modules := 𝓟 ⊗ (Scheme.Modules.pullback p₂).obj Nv
  have h𝓟' : Scheme.Modules.IsInvertible 𝓟' := h𝓟.tensor_monoidalV2 (hNv.pullback _)

  have eΛ : (Scheme.Modules.pullback εA).obj Λ ≅ 𝟙_ _ := by
    refine cancelIso F ?_
    exact (Scheme.Modules.pullbackComp F εA).app Λ ≪≫ (Scheme.Modules.pullbackCongr hε.symm).app Λ ≪≫
      ((Scheme.Modules.pullbackComp σ₀ flip).app Λ).symm ≪≫ r2 ≪≫ (Scheme.Modules.pullbackTensorUnitObjIso F).symm

  have eN : (Scheme.Modules.pullback (L.schemeNsmul ℓ)).obj N ≅ 𝟙_ _ :=
    (Scheme.Modules.pullbackComp (L.schemeNsmul ℓ) εA).app 𝓟 ≪≫ (Scheme.Modules.pullbackCongr hεπ.symm).app 𝓟 ≪≫
      ((Scheme.Modules.pullbackComp εA π).app 𝓟).symm ≪≫ (Scheme.Modules.pullback εA).mapIso eπ ≪≫ eΛ
  have eNv : (Scheme.Modules.pullback (L.schemeNsmul ℓ)).obj Nv ≅ 𝟙_ _ :=
    unit_of_tensor_unit
      ((Scheme.Modules.pullbackTensorObjIso (L.schemeNsmul ℓ) N Nv).symm ≪≫ (Scheme.Modules.pullback _).mapIso dN ≪≫
        Scheme.Modules.pullbackTensorUnitObjIso _) eN

  obtain ⟨ez⟩ := triv_of_isInvertible_field ((Scheme.Modules.pullback z).obj Nv) (hNv.pullback z)
  refine ⟨𝓟', h𝓟', ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  ·
    exact Scheme.Modules.pullbackTensorObjIso π _ _ ≪≫
      (eπ ⊗ᵢ ((Scheme.Modules.pullbackComp π p₂).app Nv ≪≫ (Scheme.Modules.pullbackCongr hπp₂).app Nv ≪≫
        ((Scheme.Modules.pullbackComp p₂ (L.schemeNsmul ℓ)).app Nv).symm ≪≫ (Scheme.Modules.pullback p₂).mapIso eNv ≪≫
        Scheme.Modules.pullbackTensorUnitObjIso p₂)) ≪≫ ρ_ _
  ·
    exact Scheme.Modules.pullbackTensorObjIso σ₀ _ _ ≪≫
      ((((Scheme.Modules.pullbackCongr hσπ).app 𝓟).symm ≪≫ ((Scheme.Modules.pullbackComp σ₀ π).app 𝓟).symm ≪≫
          (Scheme.Modules.pullback σ₀).mapIso eπ ≪≫ r1) ⊗ᵢ
        ((Scheme.Modules.pullbackComp σ₀ p₂).app Nv ≪≫ (Scheme.Modules.pullbackCongr hσp₂).app Nv ≪≫
          ((Scheme.Modules.pullbackComp S z).app Nv).symm ≪≫ (Scheme.Modules.pullback S).mapIso ez ≪≫
          Scheme.Modules.pullbackTensorUnitObjIso S)) ≪≫ λ_ _
  ·
    refine (Scheme.Modules.pullbackComp σ₀ flip).app 𝓟' ≪≫ (Scheme.Modules.pullbackCongr hε).app 𝓟' ≪≫
      ((Scheme.Modules.pullbackComp F εA).app 𝓟').symm ≪≫ (Scheme.Modules.pullback F).mapIso ?_ ≪≫
      Scheme.Modules.pullbackTensorUnitObjIso F
    exact Scheme.Modules.pullbackTensorObjIso εA _ _ ≪≫
      (Iso.refl N ⊗ᵢ ((Scheme.Modules.pullbackComp εA p₂).app Nv ≪≫ (Scheme.Modules.pullbackCongr hεp₂).app Nv ≪≫
        (Scheme.Modules.pullbackId A).app Nv)) ≪≫ dN
end S_AlgebraicGeometry_RiemannForm_exists_birigidified_pullback_oneProdNsmul_iso_mumfordBundle_of_pullback_oneProdNsmul_iso_mumfordBundle
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.RiemannForm.exists_birigidified_pullback_oneProdNsmul_iso_mumfordBundle_of_pullback_oneProdNsmul_iso_mumfordBundle
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (ℓ : ℕ)
    (𝓟 : (pullback f f).Modules) (h𝓟 : Scheme.Modules.IsInvertible 𝓟)
    (h : Nonempty ((Scheme.Modules.pullback (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ L.schemeNsmul ℓ)
          (by rw [Category.assoc, RelativeGroupLaw.schemeNsmul_over]; exact pullback.condition))).obj 𝓟 ≅
        mumfordBundle f L 𝓛)) :
    ∃ 𝓟' : (pullback f f).Modules, Scheme.Modules.IsInvertible 𝓟' ∧
      Nonempty ((Scheme.Modules.pullback (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ L.schemeNsmul ℓ)
          (by rw [Category.assoc, RelativeGroupLaw.schemeNsmul_over]; exact pullback.condition))).obj 𝓟' ≅
        mumfordBundle f L 𝓛) ∧
      Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj 𝓟' ≅ 𝟙_ _) ∧
      Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓟') ≅ 𝟙_ _) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RiemannForm_exists_birigidified_pullback_oneProdNsmul_iso_mumfordBundle_of_pullback_oneProdNsmul_iso_mumfordBundle.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RiemannForm_exists_pullback_oneProdNsmul_iso_mumfordBundle_of_forall_torsion
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_homMk int_three_isPrime int_bot_isPrime instTopologicallyFGOfFiniteType MvFormalGroup.instIsCommAddMv CerednikDrinfeld.BruhatTits.instGraphActionGLTree CerednikDrinfeld.BruhatTits.instMulActionGLVertex CerednikDrinfeld.BruhatTits.instGraphActionPGLTree CerednikDrinfeld.BruhatTits.instMulActionPGLVertex CerednikDrinfeld.Mumford.dartAction CerednikDrinfeld.FormalODModule.isComm MvFormalGroup.Hom.instNeg MvFormalGroup.End.instAddCommGroup MvFormalGroup.Hom.instAddCommGroup MvFormalGroup.End.instRing MvFormalGroup.End.instMonoid MvFormalGroup.End.instSemiring MvFormalGroup.End.instAddCommMonoid MvFormalGroup.Hom.instZero MvFormalGroup.Hom.instAdd MvFormalGroup.Hom.instAddCommMonoid CerednikDrinfeld.ShimuraCurveModel.instFieldComplex CerednikDrinfeld.ShimuraCurveModel.isCurveOverC
attribute [-instance] CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeF CerednikDrinfeld.ShimuraCurveModel.instFieldF CerednikDrinfeld.ShimuraCurveModel.instAlgebraGeometric CerednikDrinfeld.ShimuraCurveModel.instAlgebraOverComplex CerednikDrinfeld.ShimuraCurveModel.instFieldGeometric CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeC CerednikDrinfeld.ShimuraCurveModel.instFiniteTors CerednikDrinfeld.ShimuraCurveModel.isCurveOverF CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeBar CerednikDrinfeld.ShimuraCurveModel.isCurveOverBar CerednikDrinfeld.ShimuraCurveModel.instAlgebraF IsDedekindDomain.HeightOneSpectrum.instAlgebraRatAdicCompletion IsDedekindDomain.HeightOneSpectrum.instModuleRatAdicCompletion AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue CerednikDrinfeld.TwoPlaceTorsionDatum.instAddCommGroup CerednikDrinfeld.TwoPlaceTorsionDatum.instFinite CerednikDrinfeld.JPrimeTorsionDatum.instAddCommGroup CerednikDrinfeld.JPrimeTorsionDatum.instFinite
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe AlgebraicGeometry.Scheme.Modules.fibration_map_toFunctor CategoryTheory.Pseudofunctor.CoGrothendieck.homMk_base CategoryTheory.Pseudofunctor.CoGrothendieck.isoMk_hom AlgebraicGeometry.RiemannForm.thetaGroup.pt_liftOfIso AlgebraicGeometry.RiemannForm.modulePair_fiber AlgebraicGeometry.RiemannForm.pt_levelLift AlgebraicGeometry.RiemannForm.modulePair_base AlgebraicGeometry.RiemannForm.thetaGroup.pt_apply AlgebraicGeometry.RiemannForm.translationIso_hom AlgebraicGeometry.Scheme.Modules.fibration_obj CategoryTheory.Pseudofunctor.CoGrothendieck.homMk_fiber GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app Algebra.DescentCofaces.i₁_apply Algebra.DescentCofaces.i₂_apply Algebra.DescentCofaces.c₁₂_tmul Algebra.DescentCofaces.c₂₃_tmul Algebra.DescentCofaces.c₁₃_tmul MvFormalGroup.mk.injEq MvFormalGroup.nthSeries_zero MvFormalGroup.Hom.mk.sizeOf_spec MvFormalGroup.Hom.mk.injEq MvFormalGroup.mk.sizeOf_spec AlgebraicGeometry.Scheme.nilpPoints_map_val LT.LatticeTree.IntegralAut.refl_toField LT.LatticeTree.vecPair_one LT.LatticeTree.IntegralAut.mk.sizeOf_spec
attribute [-simp] LT.LatticeTree.galVec_refl LT.LatticeTree.mulVecPair_zero LT.LatticeTree.galVec_apply LT.LatticeTree.vecPair_zero LT.LatticeTree.IntegralAut.refl_toBase LT.LatticeTree.scalarGL_coe LT.LatticeTree.IntegralAut.mk.injEq LT.LatticeTree.IntegralAut.comp_toBase_apply LT.LatticeTree.IntegralAut.unitMap_coe LT.LatticeTree.latticeGal_refl LT.LatticeTree.gammaZero_coe LT.LatticeTree.Vertex.act_mk LT.LatticeTree.Vertex.galAct_mk LT.LatticeTree.twoAdicTransvection_coe LT.LatticeTree.mulVecPair_one LT.LatticeTree.diagSnd_coe LT.LatticeTree.unitOfNeZero_coe LT.LatticeTree.IntegralAut.comp_toField_apply LT.LatticeTree.mulVecLinR_apply CerednikDrinfeld.BruhatTits.vertPermHom_apply CerednikDrinfeld.BruhatTits.gl_smul_mk CerednikDrinfeld.BruhatTits.projGenLinGroup_mk_smul_vertex CerednikDrinfeld.HeckeData.mk.sizeOf_spec CerednikDrinfeld.Matching.mk.injEq CerednikDrinfeld.DegeneracyData.mk.sizeOf_spec CerednikDrinfeld.DegeneracyData.mk.injEq CerednikDrinfeld.ribbonGram_apply CerednikDrinfeld.HeckeData.mk.injEq CerednikDrinfeld.Matching.mk.sizeOf_spec ModularCurve.widthPairing_apply ModularCurve.gramMap_apply ModularCurve.degreeOn_apply CerednikDrinfeld.SpecialFormal.Rigidified.mk.injEq CerednikDrinfeld.FormalODModule.actRingHom_apply CerednikDrinfeld.SpecialFormalODModule.mk.sizeOf_spec CerednikDrinfeld.FormalODModule.Hom.mk.injEq CerednikDrinfeld.FormalODModule.map_id CerednikDrinfeld.SpecialFormal.Series.map_id CerednikDrinfeld.SpecialFormal.Rigidified.mk.sizeOf_spec CerednikDrinfeld.SpecialFormal.ModuliPackage.twist_obj
attribute [-simp] CerednikDrinfeld.SpecialFormalODModule.mk.injEq CerednikDrinfeld.FormalODModule.map_varpi CerednikDrinfeld.FormalODModule.map_act CerednikDrinfeld.SpecialFormal.ModuliPackage.mk.injEq CerednikDrinfeld.FormalODModule.mk.injEq CerednikDrinfeld.FormalODModule.Hom.mk.sizeOf_spec CerednikDrinfeld.SpecialFormal.ModuliPackage.mk.sizeOf_spec CerednikDrinfeld.FormalODModule.map_F CerednikDrinfeld.SpecialFormal.Rigidified.map_n CerednikDrinfeld.SpecialFormal.Rigidified.map_ρ CerednikDrinfeld.SpecialFormal.IsLawHom.toHom_toPowerSeries CerednikDrinfeld.SpecialFormal.Series.map_ringHom_id CerednikDrinfeld.FormalODModule.actEnd_toPowerSeries CerednikDrinfeld.SpecialFormal.Rigidified.map_X CerednikDrinfeld.FormalODModule.varpiEnd_toPowerSeries CerednikDrinfeld.FormalODModule.mk.sizeOf_spec MvFormalGroup.Hom.toPowerSeries_sub MvFormalGroup.linearPartHom_intCast MvFormalGroup.constantCoeff_negSeries MvFormalGroup.toPowerSeries_invHom MvFormalGroup.linearPartHom_neg MvFormalGroup.End.toPowerSeries_sub MvFormalGroup.End.toPowerSeries_neg MvFormalGroup.constantCoeff_invSeries MvFormalGroup.negApprox_zero MvFormalGroup.Hom.toPowerSeries_neg MvFormalGroup.Hom.toPowerSeries_neg' MvFormalGroup.linearPartHom_apply MvFormalGroup.linearPart_zero MvFormalGroup.linearPart_X MvFormalGroup.End.toPowerSeries_mul MvFormalGroup.Hom.toPowerSeries_add MvFormalGroup.End.toPowerSeries_add MvFormalGroup.End.toPowerSeries_one MvFormalGroup.End.toPowerSeries_zero MvFormalGroup.Hom.toPowerSeries_zero MvFormalGroup.linearPartHom_natCast MvFormalGroup.Hom.toPowerSeries_zero' MvFormalGroup.End.toPowerSeries_natCast CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.injEq
attribute [-simp] CerednikDrinfeld.QM.mapPt_coe CerednikDrinfeld.QM.FakeEllipticCurve.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.mk.injEq CerednikDrinfeld.ShimuraCurveModel.coe_torsionHecke_apply CerednikDrinfeld.ShimuraCurveModel.galJ_apply CerednikDrinfeld.ShimuraCurveModel.heckeGenJ_apply CerednikDrinfeld.ShimuraCurveModel.coe_torsionGal_apply CerednikDrinfeld.ShimuraCurveModel.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.signTwist_heckeGen CerednikDrinfeld.ShimuraCurveModel.coe_restrictTors_apply Submodule.finiteAdeleEvalAt_tmul Submodule.val_finiteIdeleDiagonal_apply QuaternionAlgebra.reducedNorm_coe QuaternionAlgebra.reducedNorm_one₂ QuaternionAlgebra.reducedTrace_mk QuaternionAlgebra.reducedNorm_mk QuaternionAlgebra.reducedNorm_neg QuaternionAlgebra.reducedNorm_zero₅ QuaternionAlgebra.reducedNorm_star ModularCurve.UniformizedHeckeCurve.mk.sizeOf_spec ModularCurve.UniformizedHeckeCurve.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.sizeOf_spec ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff
attribute [-simp] ModularCurve.coeffMap_id ModularCurve.coeffMap_single AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul
attribute [-simp] AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul CerednikDrinfeld.TwoPlaceTorsionDatum.snd_T CerednikDrinfeld.TwoPlaceTorsionDatum.snd_toric CerednikDrinfeld.TwoPlaceTorsionDatum.mk.injEq CerednikDrinfeld.TwoPlaceTorsionDatum.fst_T CerednikDrinfeld.TwoPlaceTorsionDatum.mk.sizeOf_spec CerednikDrinfeld.TwoPlaceTorsionDatum.fst_D CerednikDrinfeld.TwoPlaceTorsionDatum.snd_D CerednikDrinfeld.TwoPlaceTorsionDatum.fst_toric ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd GoodReductionJacobian.BareDeformation.mk.sizeOf_spec GoodReductionJacobian.BareDeformation.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd
attribute [-simp] AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation"

namespace MumfordBundleNsmulFactor

theorem isInvertible_mumfordBundle {k : Type} [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    Scheme.Modules.IsInvertible (mumfordBundle f L 𝓛) :=
  (h𝓛.pullback _).tensor_monoidalV2 ((h𝓛.dual_monoidalV2.1.pullback _).tensor_monoidalV2 (h𝓛.dual_monoidalV2.1.pullback _))

end MumfordBundleNsmulFactor

open MumfordBundleNsmulFactor in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (hK : ∀ Q : L.AlgPoints hc k, ℓ • Q = 0 →
      Nonempty ((Scheme.Modules.pullback (translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))).obj 𝓛 ≅ 𝓛)) :
    ∃ 𝓟 : (pullback f f).Modules, Scheme.Modules.IsInvertible 𝓟 ∧
      Nonempty ((Scheme.Modules.pullback (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ L.schemeNsmul ℓ)
          (by rw [Category.assoc, RelativeGroupLaw.schemeNsmul_over]; exact pullback.condition))).obj 𝓟 ≅
        mumfordBundle f L 𝓛) ∧
      Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj 𝓟 ≅ 𝟙_ _) ∧
      Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓟) ≅ 𝟙_ _) := by
  obtain ⟨𝓟, h𝓟, hiso⟩ :=
    AlgebraicGeometry.RiemannForm.exists_isInvertible_pullback_oneProdNsmul_iso_of_forall_torsion_pullback_oneProdTranslation_iso
      k f L hc hA g hdim ℓ hℓ (mumfordBundle f L 𝓛) (isInvertible_mumfordBundle f L 𝓛 h𝓛)
      (AlgebraicGeometry.Polarisation.nonempty_sliceAt_zero_mumfordBundle_iso_unit_and_swap k f L hc 𝓛 h𝓛).2
      (fun Q hQ => AlgebraicGeometry.RiemannForm.nonempty_pullback_oneProdTranslation_mumfordBundle_iso_of_nonempty_pullback_translation_iso
        k f L hc hA 𝓛 h𝓛 g hdim Q (hK Q hQ))
  exact AlgebraicGeometry.RiemannForm.exists_birigidified_pullback_oneProdNsmul_iso_mumfordBundle_of_pullback_oneProdNsmul_iso_mumfordBundle
    k f L hc hA 𝓛 h𝓛 ℓ 𝓟 h𝓟 hiso
end S_AlgebraicGeometry_RiemannForm_exists_pullback_oneProdNsmul_iso_mumfordBundle_of_forall_torsion
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_homMk int_three_isPrime int_bot_isPrime instTopologicallyFGOfFiniteType MvFormalGroup.instIsCommAddMv CerednikDrinfeld.BruhatTits.instGraphActionGLTree CerednikDrinfeld.BruhatTits.instMulActionGLVertex CerednikDrinfeld.BruhatTits.instGraphActionPGLTree CerednikDrinfeld.BruhatTits.instMulActionPGLVertex CerednikDrinfeld.Mumford.dartAction CerednikDrinfeld.FormalODModule.isComm MvFormalGroup.Hom.instNeg MvFormalGroup.End.instAddCommGroup MvFormalGroup.Hom.instAddCommGroup MvFormalGroup.End.instRing MvFormalGroup.End.instMonoid MvFormalGroup.End.instSemiring MvFormalGroup.End.instAddCommMonoid MvFormalGroup.Hom.instZero MvFormalGroup.Hom.instAdd MvFormalGroup.Hom.instAddCommMonoid CerednikDrinfeld.ShimuraCurveModel.instFieldComplex CerednikDrinfeld.ShimuraCurveModel.isCurveOverC
attribute [-instance] CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeF CerednikDrinfeld.ShimuraCurveModel.instFieldF CerednikDrinfeld.ShimuraCurveModel.instAlgebraGeometric CerednikDrinfeld.ShimuraCurveModel.instAlgebraOverComplex CerednikDrinfeld.ShimuraCurveModel.instFieldGeometric CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeC CerednikDrinfeld.ShimuraCurveModel.instFiniteTors CerednikDrinfeld.ShimuraCurveModel.isCurveOverF CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeBar CerednikDrinfeld.ShimuraCurveModel.isCurveOverBar CerednikDrinfeld.ShimuraCurveModel.instAlgebraF IsDedekindDomain.HeightOneSpectrum.instAlgebraRatAdicCompletion IsDedekindDomain.HeightOneSpectrum.instModuleRatAdicCompletion AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue CerednikDrinfeld.TwoPlaceTorsionDatum.instAddCommGroup CerednikDrinfeld.TwoPlaceTorsionDatum.instFinite CerednikDrinfeld.JPrimeTorsionDatum.instAddCommGroup CerednikDrinfeld.JPrimeTorsionDatum.instFinite
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe AlgebraicGeometry.Scheme.Modules.fibration_map_toFunctor CategoryTheory.Pseudofunctor.CoGrothendieck.homMk_base CategoryTheory.Pseudofunctor.CoGrothendieck.isoMk_hom AlgebraicGeometry.RiemannForm.thetaGroup.pt_liftOfIso AlgebraicGeometry.RiemannForm.modulePair_fiber AlgebraicGeometry.RiemannForm.pt_levelLift AlgebraicGeometry.RiemannForm.modulePair_base AlgebraicGeometry.RiemannForm.thetaGroup.pt_apply AlgebraicGeometry.RiemannForm.translationIso_hom AlgebraicGeometry.Scheme.Modules.fibration_obj CategoryTheory.Pseudofunctor.CoGrothendieck.homMk_fiber GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app Algebra.DescentCofaces.i₁_apply Algebra.DescentCofaces.i₂_apply Algebra.DescentCofaces.c₁₂_tmul Algebra.DescentCofaces.c₂₃_tmul Algebra.DescentCofaces.c₁₃_tmul MvFormalGroup.mk.injEq MvFormalGroup.nthSeries_zero MvFormalGroup.Hom.mk.sizeOf_spec MvFormalGroup.Hom.mk.injEq MvFormalGroup.mk.sizeOf_spec AlgebraicGeometry.Scheme.nilpPoints_map_val LT.LatticeTree.IntegralAut.refl_toField LT.LatticeTree.vecPair_one LT.LatticeTree.IntegralAut.mk.sizeOf_spec
attribute [-simp] LT.LatticeTree.galVec_refl LT.LatticeTree.mulVecPair_zero LT.LatticeTree.galVec_apply LT.LatticeTree.vecPair_zero LT.LatticeTree.IntegralAut.refl_toBase LT.LatticeTree.scalarGL_coe LT.LatticeTree.IntegralAut.mk.injEq LT.LatticeTree.IntegralAut.comp_toBase_apply LT.LatticeTree.IntegralAut.unitMap_coe LT.LatticeTree.latticeGal_refl LT.LatticeTree.gammaZero_coe LT.LatticeTree.Vertex.act_mk LT.LatticeTree.Vertex.galAct_mk LT.LatticeTree.twoAdicTransvection_coe LT.LatticeTree.mulVecPair_one LT.LatticeTree.diagSnd_coe LT.LatticeTree.unitOfNeZero_coe LT.LatticeTree.IntegralAut.comp_toField_apply LT.LatticeTree.mulVecLinR_apply CerednikDrinfeld.BruhatTits.vertPermHom_apply CerednikDrinfeld.BruhatTits.gl_smul_mk CerednikDrinfeld.BruhatTits.projGenLinGroup_mk_smul_vertex CerednikDrinfeld.HeckeData.mk.sizeOf_spec CerednikDrinfeld.Matching.mk.injEq CerednikDrinfeld.DegeneracyData.mk.sizeOf_spec CerednikDrinfeld.DegeneracyData.mk.injEq CerednikDrinfeld.ribbonGram_apply CerednikDrinfeld.HeckeData.mk.injEq CerednikDrinfeld.Matching.mk.sizeOf_spec ModularCurve.widthPairing_apply ModularCurve.gramMap_apply ModularCurve.degreeOn_apply CerednikDrinfeld.SpecialFormal.Rigidified.mk.injEq CerednikDrinfeld.FormalODModule.actRingHom_apply CerednikDrinfeld.SpecialFormalODModule.mk.sizeOf_spec CerednikDrinfeld.FormalODModule.Hom.mk.injEq CerednikDrinfeld.FormalODModule.map_id CerednikDrinfeld.SpecialFormal.Series.map_id CerednikDrinfeld.SpecialFormal.Rigidified.mk.sizeOf_spec CerednikDrinfeld.SpecialFormal.ModuliPackage.twist_obj
attribute [-simp] CerednikDrinfeld.SpecialFormalODModule.mk.injEq CerednikDrinfeld.FormalODModule.map_varpi CerednikDrinfeld.FormalODModule.map_act CerednikDrinfeld.SpecialFormal.ModuliPackage.mk.injEq CerednikDrinfeld.FormalODModule.mk.injEq CerednikDrinfeld.FormalODModule.Hom.mk.sizeOf_spec CerednikDrinfeld.SpecialFormal.ModuliPackage.mk.sizeOf_spec CerednikDrinfeld.FormalODModule.map_F CerednikDrinfeld.SpecialFormal.Rigidified.map_n CerednikDrinfeld.SpecialFormal.Rigidified.map_ρ CerednikDrinfeld.SpecialFormal.IsLawHom.toHom_toPowerSeries CerednikDrinfeld.SpecialFormal.Series.map_ringHom_id CerednikDrinfeld.FormalODModule.actEnd_toPowerSeries CerednikDrinfeld.SpecialFormal.Rigidified.map_X CerednikDrinfeld.FormalODModule.varpiEnd_toPowerSeries CerednikDrinfeld.FormalODModule.mk.sizeOf_spec MvFormalGroup.Hom.toPowerSeries_sub MvFormalGroup.linearPartHom_intCast MvFormalGroup.constantCoeff_negSeries MvFormalGroup.toPowerSeries_invHom MvFormalGroup.linearPartHom_neg MvFormalGroup.End.toPowerSeries_sub MvFormalGroup.End.toPowerSeries_neg MvFormalGroup.constantCoeff_invSeries MvFormalGroup.negApprox_zero MvFormalGroup.Hom.toPowerSeries_neg MvFormalGroup.Hom.toPowerSeries_neg' MvFormalGroup.linearPartHom_apply MvFormalGroup.linearPart_zero MvFormalGroup.linearPart_X MvFormalGroup.End.toPowerSeries_mul MvFormalGroup.Hom.toPowerSeries_add MvFormalGroup.End.toPowerSeries_add MvFormalGroup.End.toPowerSeries_one MvFormalGroup.End.toPowerSeries_zero MvFormalGroup.Hom.toPowerSeries_zero MvFormalGroup.linearPartHom_natCast MvFormalGroup.Hom.toPowerSeries_zero' MvFormalGroup.End.toPowerSeries_natCast CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.injEq
attribute [-simp] CerednikDrinfeld.QM.mapPt_coe CerednikDrinfeld.QM.FakeEllipticCurve.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.mk.injEq CerednikDrinfeld.ShimuraCurveModel.coe_torsionHecke_apply CerednikDrinfeld.ShimuraCurveModel.galJ_apply CerednikDrinfeld.ShimuraCurveModel.heckeGenJ_apply CerednikDrinfeld.ShimuraCurveModel.coe_torsionGal_apply CerednikDrinfeld.ShimuraCurveModel.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.signTwist_heckeGen CerednikDrinfeld.ShimuraCurveModel.coe_restrictTors_apply Submodule.finiteAdeleEvalAt_tmul Submodule.val_finiteIdeleDiagonal_apply QuaternionAlgebra.reducedNorm_coe QuaternionAlgebra.reducedNorm_one₂ QuaternionAlgebra.reducedTrace_mk QuaternionAlgebra.reducedNorm_mk QuaternionAlgebra.reducedNorm_neg QuaternionAlgebra.reducedNorm_zero₅ QuaternionAlgebra.reducedNorm_star ModularCurve.UniformizedHeckeCurve.mk.sizeOf_spec ModularCurve.UniformizedHeckeCurve.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.sizeOf_spec ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff
attribute [-simp] ModularCurve.coeffMap_id ModularCurve.coeffMap_single AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul
attribute [-simp] AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul CerednikDrinfeld.TwoPlaceTorsionDatum.snd_T CerednikDrinfeld.TwoPlaceTorsionDatum.snd_toric CerednikDrinfeld.TwoPlaceTorsionDatum.mk.injEq CerednikDrinfeld.TwoPlaceTorsionDatum.fst_T CerednikDrinfeld.TwoPlaceTorsionDatum.mk.sizeOf_spec CerednikDrinfeld.TwoPlaceTorsionDatum.fst_D CerednikDrinfeld.TwoPlaceTorsionDatum.snd_D CerednikDrinfeld.TwoPlaceTorsionDatum.fst_toric ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd GoodReductionJacobian.BareDeformation.mk.sizeOf_spec GoodReductionJacobian.BareDeformation.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd
attribute [-simp] AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.RiemannForm.exists_pullback_oneProdNsmul_iso_mumfordBundle_of_forall_torsion
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (hK : ∀ Q : L.AlgPoints hc k, ℓ • Q = 0 →
      Nonempty ((Scheme.Modules.pullback (translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))).obj 𝓛 ≅ 𝓛)) :
    ∃ 𝓟 : (pullback f f).Modules, Scheme.Modules.IsInvertible 𝓟 ∧
      Nonempty ((Scheme.Modules.pullback (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ L.schemeNsmul ℓ)
          (by rw [Category.assoc, RelativeGroupLaw.schemeNsmul_over]; exact pullback.condition))).obj 𝓟 ≅
        mumfordBundle f L 𝓛) ∧
      Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj 𝓟 ≅ 𝟙_ _) ∧
      Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓟) ≅ 𝟙_ _) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RiemannForm_exists_pullback_oneProdNsmul_iso_mumfordBundle_of_forall_torsion.solution
end
