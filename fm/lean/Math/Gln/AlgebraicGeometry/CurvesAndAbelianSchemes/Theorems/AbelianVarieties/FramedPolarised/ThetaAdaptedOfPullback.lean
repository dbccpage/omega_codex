import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.AdaptedFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.TransportIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.Pullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.CompLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.UniqueUpToBaseUnit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianGlobalFunctionsOfBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.GroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.FrameBasis
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.BaseChangeHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.ActionByAdditiveCharacter
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_SchrodingerFrame_exists_sigma_eq_baseScalar_smul_of_isUnit

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

universe u

namespace RescaleSol

variable {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)} {L : RelativeGroupLaw S f}
  {𝓛 : A.Modules} {R : Type u} [CommRing R] {t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)}

theorem translate_app_baseScalar (x : SchemeHomOver t f) (r : R) :
    (Polarisation.translate f L t x).app ⊤ (Polarisation.baseScalar f t r) = Polarisation.baseScalar f t r := by
  unfold Polarisation.baseScalar
  show ((pullback.snd f t).appTop ≫ (Polarisation.translate f L t x).appTop).hom _ = _
  rw [← Scheme.Hom.comp_appTop, Polarisation.translate_snd]

theorem act_baseScalar_smul (θ : Polarisation.ThetaPt f L 𝓛 t) (r : R)
    (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)) :
    θ.act (Polarisation.baseScalar f t r • s) = Polarisation.baseScalar f t r • θ.act s := by
  unfold Polarisation.ThetaPt.act
  rw [Scheme.Modules.pullbackLocalSection_smul, Scheme.Modules.Hom.app_smul, translate_app_baseScalar]
  rfl

theorem baseScalar_mul (r r' : R) :
    Polarisation.baseScalar f t (r * r') = Polarisation.baseScalar f t r * Polarisation.baseScalar f t r' := by
  unfold Polarisation.baseScalar
  rw [map_mul, map_mul]

end RescaleSol

theorem solution
    {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)} {L : RelativeGroupLaw S f}
    {𝓛 : A.Modules} {R : Type u} [CommRing R] {t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)}
    {g : ℕ} {δ : Fin g → ℕ} [hδ : ∀ i, NeZero (δ i)]
    (F : Polarisation.SchrodingerFrame f L 𝓛 t δ) (c : R) (hc : IsUnit c) :
    ∃ F' : Polarisation.SchrodingerFrame f L 𝓛 t δ,
      (∀ h, F'.σ h = Polarisation.baseScalar f t c • F.σ h) ∧ F'.lift = F.lift ∧ F'.dualLift = F.dualLift := by
  classical
  obtain ⟨cinv, hcinv⟩ : ∃ cinv : R, c * cinv = 1 := hc.exists_right_inv
  let u : Γ(pullback f t, ⊤) := Polarisation.baseScalar f t c
  refine ⟨{ σ := fun h => u • F.σ h
            basis := ?basis
            lift := F.lift
            dualLift := F.dualLift
            lift_act := ?la
            dualLift_act := ?da }, fun h => rfl, rfl, rfl⟩
  case la =>
    intro h h'
    show (F.lift h).act (Polarisation.baseScalar f t c • F.σ h') = Polarisation.baseScalar f t c • F.σ (h + h')
    rw [RescaleSol.act_baseScalar_smul, F.lift_act]
  case da =>
    intro χ h
    show (F.dualLift χ).act (Polarisation.baseScalar f t c • F.σ h) =
      Polarisation.baseScalar f t (χ h) • (Polarisation.baseScalar f t c • F.σ h)
    rw [RescaleSol.act_baseScalar_smul, F.dualLift_act, smul_smul, smul_smul, mul_comm]
  case basis =>

    have hmul : Function.Bijective fun d : ((i : Fin g) → ZMod (δ i)) → R => fun h => d h * c := by
      refine Function.bijective_iff_has_inverse.mpr ⟨fun d h => d h * cinv, fun d => ?_, fun d => ?_⟩
      · funext h; show d h * c * cinv = d h; rw [mul_assoc, hcinv, mul_one]
      · funext h; show d h * cinv * c = d h; rw [mul_assoc, mul_comm cinv, hcinv, mul_one]
    have key : (fun d : ((i : Fin g) → ZMod (δ i)) → R => ∑ h, Polarisation.baseScalar f t (d h) • (u • F.σ h)) =
        (fun d : ((i : Fin g) → ZMod (δ i)) → R => ∑ h, Polarisation.baseScalar f t (d h) • F.σ h) ∘
          (fun d => fun h => d h * c) := by
      funext d
      show ∑ h, Polarisation.baseScalar f t (d h) • (Polarisation.baseScalar f t c • F.σ h) =
        ∑ h, Polarisation.baseScalar f t (d h * c) • F.σ h
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [smul_smul, RescaleSol.baseScalar_mul]
    rw [key]
    exact F.basis.comp hmul
end S_AlgebraicGeometry_Polarisation_SchrodingerFrame_exists_sigma_eq_baseScalar_smul_of_isUnit
end FermatProofs
end
section

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

universe u

theorem AlgebraicGeometry.Polarisation.SchrodingerFrame.exists_sigma_eq_baseScalar_smul_of_isUnit
    {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)} {L : RelativeGroupLaw S f}
    {𝓛 : A.Modules} {R : Type u} [CommRing R] {t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)}
    {g : ℕ} {δ : Fin g → ℕ} [hδ : ∀ i, NeZero (δ i)]
    (F : Polarisation.SchrodingerFrame f L 𝓛 t δ) (c : R) (hc : IsUnit c) :
    ∃ F' : Polarisation.SchrodingerFrame f L 𝓛 t δ,
      (∀ h, F'.σ h = Polarisation.baseScalar f t c • F.σ h) ∧ F'.lift = F.lift ∧ F'.dualLift = F.dualLift := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_SchrodingerFrame_exists_sigma_eq_baseScalar_smul_of_isUnit.solution
end
section

namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isUnit_forall_app_pullbackLocalSection_frame_eq_baseScalar_smul
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left
attribute [-simp] NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem solution
    {g N n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S')
    (gA : X'.A ⟶ X.A) (hg : CategoryTheory.IsPullback gA X'.f X.f (Spec.map (CommRingCat.ofHom φ)))
    (hproj : letI : Algebra S S' := φ.toAlgebra; X'.frame.toProj ≫ ProjSpace.map S S' N = gA ≫ X.frame.toProj)
    (b : pullback X'.f (𝟙 (Spec (CommRingCat.of S'))) ⟶ pullback X.f (𝟙 (Spec (CommRingCat.of S))))
    (hb₁ : b ≫ pullback.fst X.f (𝟙 _) = pullback.fst X'.f (𝟙 _) ≫ gA)
    (hb₂ : b ≫ pullback.snd X.f (𝟙 _) = pullback.snd X'.f (𝟙 _) ≫ Spec.map (CommRingCat.ofHom φ))
    (c : (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 _))).obj X.pol) ≅
      (Scheme.Modules.pullback (pullback.fst X'.f (𝟙 _))).obj X'.pol)

    (τ : Fin (N + 1) → Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).obj X.pol, ⊤))
    (hτ : ∀ i : Fin (N + 1), τ i =
      (Scheme.Modules.pullbackLocalSection (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) (X.frame.σ i) :
        Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).obj X.pol,
          (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) ⁻¹ᵁ ⊤)))
    (τ' : Fin (N + 1) → Γ((Scheme.Modules.pullback (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S'))))).obj X'.pol, ⊤))
    (hτ' : ∀ i : Fin (N + 1), τ' i =
      (Scheme.Modules.pullbackLocalSection (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S')))) (X'.frame.σ i) :
        Γ((Scheme.Modules.pullback (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S'))))).obj X'.pol,
          (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S')))) ⁻¹ᵁ ⊤))) :
    ∃ u : S', IsUnit u ∧ ∀ i : Fin (N + 1),
      c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection b (τ i) :
          Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 _))).obj X.pol), ⊤)) =
        Polarisation.baseScalar X'.f (𝟙 (Spec (CommRingCat.of S'))) u • τ' i := by
  classical
  letI algφ : Algebra S S' := φ.toAlgebra
  have hφ : (algebraMap S S' : S →+* S') = φ := rfl
  haveI : IsIso (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S')))) := inferInstance
  have hsnd' : (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S')))) ≫ X'.f = (pullback.snd X'.f (𝟙 (Spec (CommRingCat.of S')))) := by rw [pullback.condition, Category.comp_id]

  have sq : IsPullback (b ≫ (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))) (pullback.snd X'.f (𝟙 (Spec (CommRingCat.of S')))) X.f (Spec.map (CommRingCat.ofHom (algebraMap S S'))) := by
    rw [hb₁, ← hsnd', hφ]
    exact IsPullback.of_iso hg (asIso (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S'))))).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)

  obtain ⟨𝔅, h𝔅σ, h𝔅proj, -⟩ :=
    AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback sq X.frame

  let κ : (Scheme.Modules.pullback (b ≫ (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))))).obj X.pol ≅ (Scheme.Modules.pullback (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S'))))).obj X'.pol :=
    ((Scheme.Modules.pullbackComp b (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).app X.pol).symm ≪≫ c
  obtain ⟨𝔅', h𝔅'proj, h𝔅'σ⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_of_iso 𝔅 κ
  have hσB : ∀ i, 𝔅'.σ i = c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection b (τ i) :
      Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 _))).obj X.pol), ⊤)) := by
    intro i
    rw [h𝔅'σ, h𝔅σ, hτ i]
    show c.hom.app ⊤ (((Scheme.Modules.pullbackComp b (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).app X.pol).inv.app ⊤
      (Scheme.Modules.pullbackLocalSection (b ≫ (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))) (X.frame.σ i))) = _
    congr 1
    have h := AlgebraicGeometry.Scheme.Modules.pullbackComp_hom_app_pullbackLocalSection b (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) X.pol ⊤ (X.frame.σ i)
    rw [← h]
    change (((Scheme.Modules.pullbackComp b (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).hom.app X.pol) ≫
      ((Scheme.Modules.pullbackComp b (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).inv.app X.pol)).app ⊤ _ = _
    rw [Iso.hom_inv_id_app, Scheme.Modules.Hom.id_app]
    rfl

  obtain ⟨𝔄, h𝔄σ, h𝔄proj⟩ : ∃ 𝔄 : Scheme.Modules.ProjPresentation ((Scheme.Modules.pullback (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S'))))).obj X'.pol) (pullback.snd X'.f (𝟙 (Spec (CommRingCat.of S')))) N,
      (∀ i, 𝔄.σ i = (((Scheme.Modules.pullbackPushforwardAdjunction (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S'))))).unit.app X'.pol).app ⊤) (X'.frame.σ i)) ∧
      𝔄.toProj = (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S')))) ≫ X'.frame.toProj := by
    have key : ∀ (f₀ : pullback X'.f (𝟙 (Spec (CommRingCat.of S'))) ⟶ Spec (CommRingCat.of S')) (hf : (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S')))) ≫ X'.f = f₀),
        ∃ 𝔄 : Scheme.Modules.ProjPresentation ((Scheme.Modules.pullback (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S'))))).obj X'.pol) f₀ N,
          (∀ i, 𝔄.σ i = (((Scheme.Modules.pullbackPushforwardAdjunction (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S'))))).unit.app X'.pol).app ⊤) (X'.frame.σ i)) ∧
          𝔄.toProj = (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S')))) ≫ X'.frame.toProj := by
      intro f₀ hf
      subst hf
      exact AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq _ _
    exact key _ hsnd'
  have hσA : ∀ i, 𝔄.σ i = τ' i := fun i => by rw [h𝔄σ, hτ' i]; rfl

  have hproj' : 𝔄.toProj = 𝔅'.toProj := by
    rw [h𝔅'proj, h𝔄proj]
    apply (AlgebraicGeometry.ProjSpace.isPullback_map S S' N).hom_ext
    · rw [Category.assoc, hproj, ← Category.assoc, ← hb₁, h𝔅proj, Category.assoc]
    · rw [Category.assoc, X'.frame.toProj_π, 𝔅.toProj_π, hsnd']

  have hΓ : Function.Bijective fun r : S' => (pullback.snd X'.f (𝟙 (Spec (CommRingCat.of S')))).appTop ((Scheme.ΓSpecIso (.of S')).inv r) := by
    have heq : Scheme.TwoAffineOpenCover.specMap S' S' = 𝟙 (Spec (CommRingCat.of S')) := by
      show Spec.map (CommRingCat.ofHom (RingHom.id S')) = 𝟙 _
      rw [CommRingCat.ofHom_id, Spec.map_id]
    have hQ := X'.bundle.bijective_algebraMap_sections_pullback S'
    let e : pullback X'.f (Scheme.TwoAffineOpenCover.specMap S' S') ≅ pullback X'.f (𝟙 (Spec (CommRingCat.of S'))) :=
      pullback.congrHom rfl heq
    have he : e.hom ≫ (pullback.snd X'.f (𝟙 (Spec (CommRingCat.of S')))) = pullback.snd X'.f (Scheme.TwoAffineOpenCover.specMap S' S') := by
      simp only [e, pullback.congrHom, pullback.map, Category.comp_id]
      exact pullback.lift_snd _ _ _

    have hfun : (fun r : S' => (pullback.snd X'.f (𝟙 (Spec (CommRingCat.of S')))).appTop ((Scheme.ΓSpecIso (.of S')).inv r)) =
        (fun y => e.inv.appTop y) ∘
          (fun r : S' => (pullback.snd X'.f (Scheme.TwoAffineOpenCover.specMap S' S')).appTop ((Scheme.ΓSpecIso (.of S')).inv r)) := by
      funext r
      show _ = e.inv.appTop ((pullback.snd X'.f (Scheme.TwoAffineOpenCover.specMap S' S')).appTop _)
      rw [← he, Scheme.Hom.comp_appTop]
      change _ = ((e.hom.appTop ≫ e.inv.appTop)) (((pullback.snd X'.f (𝟙 (Spec (CommRingCat.of S'))))).appTop _)
      rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
      rfl
    have hbij_e : Function.Bijective (fun y => e.inv.appTop y) := by
      refine Function.bijective_iff_has_inverse.mpr ⟨fun z => e.hom.appTop z, fun y => ?_, fun z => ?_⟩
      · change (e.inv.appTop ≫ e.hom.appTop) y = y
        rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]; rfl
      · change (e.hom.appTop ≫ e.inv.appTop) z = z
        rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]; rfl
    have hQ' : Function.Bijective (fun r : S' =>
        (pullback.snd X'.f (Scheme.TwoAffineOpenCover.specMap S' S')).appTop ((Scheme.ΓSpecIso (.of S')).inv r)) := by
      convert hQ using 2 with r
      rw [Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom]
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    rw [hfun]
    exact hbij_e.comp hQ'

  obtain ⟨u, hu⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_unit_appTop_smul_eq_of_toProj_eq_of_bijective
    𝔄 𝔅' hproj' hΓ
  refine ⟨(u : S'), u.isUnit, fun i => ?_⟩
  rw [← hσB i, hu i, hσA i]
  rfl
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isUnit_forall_app_pullbackLocalSection_frame_eq_baseScalar_smul
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply
attribute [-simp] IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe
attribute [-simp] AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isUnit_forall_app_pullbackLocalSection_frame_eq_baseScalar_smul
    {g N n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S')
    (gA : X'.A ⟶ X.A) (hg : CategoryTheory.IsPullback gA X'.f X.f (Spec.map (CommRingCat.ofHom φ)))
    (hproj : letI : Algebra S S' := φ.toAlgebra; X'.frame.toProj ≫ ProjSpace.map S S' N = gA ≫ X.frame.toProj)
    (b : pullback X'.f (𝟙 (Spec (CommRingCat.of S'))) ⟶ pullback X.f (𝟙 (Spec (CommRingCat.of S))))
    (hb₁ : b ≫ pullback.fst X.f (𝟙 _) = pullback.fst X'.f (𝟙 _) ≫ gA)
    (hb₂ : b ≫ pullback.snd X.f (𝟙 _) = pullback.snd X'.f (𝟙 _) ≫ Spec.map (CommRingCat.ofHom φ))
    (c : (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 _))).obj X.pol) ≅
      (Scheme.Modules.pullback (pullback.fst X'.f (𝟙 _))).obj X'.pol)

    (τ : Fin (N + 1) → Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).obj X.pol, ⊤))
    (hτ : ∀ i : Fin (N + 1), τ i =
      (Scheme.Modules.pullbackLocalSection (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) (X.frame.σ i) :
        Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).obj X.pol,
          (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) ⁻¹ᵁ ⊤)))
    (τ' : Fin (N + 1) → Γ((Scheme.Modules.pullback (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S'))))).obj X'.pol, ⊤))
    (hτ' : ∀ i : Fin (N + 1), τ' i =
      (Scheme.Modules.pullbackLocalSection (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S')))) (X'.frame.σ i) :
        Γ((Scheme.Modules.pullback (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S'))))).obj X'.pol,
          (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S')))) ⁻¹ᵁ ⊤))) :
    ∃ u : S', IsUnit u ∧ ∀ i : Fin (N + 1),
      c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection b (τ i) :
          Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 _))).obj X.pol), ⊤)) =
        Polarisation.baseScalar X'.f (𝟙 (Spec (CommRingCat.of S'))) u • τ' i := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isUnit_forall_app_pullbackLocalSection_frame_eq_baseScalar_smul.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isPullback
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply
attribute [-simp] IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem solution
    {g N n : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (ζ : S) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S')
    (h : FramedPolarisedAbelianScheme.IsPullback φ X X') (hX : X.IsThetaAdapted δ e) :
    X'.IsThetaAdapted δ e := by
  classical
  obtain ⟨F, hF⟩ := hX
  obtain ⟨gA, hg, hmul, hP, ⟨ιpol⟩, hproj⟩ := h

  set pr := pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))) with hpr
  set pr' := pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S'))) with hpr'
  have hcond : (pr' ≫ gA) ≫ X.f =
      (pullback.snd X'.f (𝟙 _) ≫ Spec.map (CommRingCat.ofHom φ)) ≫ 𝟙 (Spec (CommRingCat.of S)) := by
    rw [Category.assoc, hg.w, ← Category.assoc, Category.comp_id]
    simp only [hpr']
    rw [pullback.condition, Category.assoc, Category.id_comp]
  let b : pullback X'.f (𝟙 (Spec (CommRingCat.of S'))) ⟶ pullback X.f (𝟙 (Spec (CommRingCat.of S))) :=
    pullback.lift (pr' ≫ gA) (pullback.snd X'.f (𝟙 _) ≫ Spec.map (CommRingCat.ofHom φ)) hcond
  have hb₁ : b ≫ pullback.fst X.f (𝟙 _) = pullback.fst X'.f (𝟙 _) ≫ gA := pullback.lift_fst _ _ _
  have hb₂ : b ≫ pullback.snd X.f (𝟙 _) = pullback.snd X'.f (𝟙 _) ≫ Spec.map (CommRingCat.ofHom φ) := pullback.lift_snd _ _ _

  let c : (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 _))).obj X.pol) ≅
      (Scheme.Modules.pullback (pullback.fst X'.f (𝟙 _))).obj X'.pol :=
    (Scheme.Modules.pullbackComp b (pullback.fst X.f (𝟙 _))).app X.pol ≪≫
      (Scheme.Modules.pullbackCongr hb₁).app X.pol ≪≫
      ((Scheme.Modules.pullbackComp (pullback.fst X'.f (𝟙 _)) gA).app X.pol).symm ≪≫
      (Scheme.Modules.pullback (pullback.fst X'.f (𝟙 _))).mapIso ιpol

  have hr : Spec.map (CommRingCat.ofHom φ) ≫ 𝟙 (Spec (CommRingCat.of S)) =
      𝟙 (Spec (CommRingCat.of S')) ≫ Spec.map (CommRingCat.ofHom φ) := by simp
  obtain ⟨β, hβpt, hβact, hβsc, hβu⟩ :=
    AlgebraicGeometry.Polarisation.ThetaPt.exists_monoidHom_pt_comp_eq_act_eq_of_isPullback φ X.L X'.L gA hg hmul X.pol X'.pol (𝟙 _) (𝟙 _) φ hr b hb₁ hb₂ c

  let T : Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).obj X.pol, ⊤) →
      Γ((Scheme.Modules.pullback (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S'))))).obj X'.pol, ⊤) :=
    fun s => c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection b s :
      Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 _))).obj X.pol), ⊤))
  have hTact : ∀ (θ : ThetaPt X.f X.L X.pol (𝟙 _)) s, (β θ).act (T s) = T (θ.act s) := fun θ s => hβact θ s

  let σ' : ((i : Fin g) → ZMod (δ i)) →
      Γ((Scheme.Modules.pullback (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S'))))).obj X'.pol, ⊤) :=
    fun hh => (Scheme.Modules.pullbackLocalSection (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S')))) (X'.frame.σ (e.symm hh)) :
      Γ((Scheme.Modules.pullback (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S'))))).obj X'.pol,
        (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S')))) ⁻¹ᵁ ⊤))
  have hσ' : ∀ i : Fin (N + 1), σ' (e i) =
      (Scheme.Modules.pullbackLocalSection (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S')))) (X'.frame.σ i) :
        Γ((Scheme.Modules.pullback (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S'))))).obj X'.pol,
          (pullback.fst X'.f (𝟙 (Spec (CommRingCat.of S')))) ⁻¹ᵁ ⊤)) := by
    intro i; simp only [σ', Equiv.symm_apply_apply]
  obtain ⟨u, hu, hunit⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isUnit_forall_app_pullbackLocalSection_frame_eq_baseScalar_smul φ X X' gA hg hproj b hb₁ hb₂ c (fun i => F.σ (e i)) hF (fun i => σ' (e i)) hσ'
  have hTσ : ∀ hh, T (F.σ hh) = Polarisation.baseScalar X'.f (𝟙 _) u • σ' hh := by
    intro hh; have := hunit (e.symm hh); simpa only [Equiv.apply_symm_apply] using this

  have hbapp : ∀ r : S, b.app ⊤ (Polarisation.baseScalar X.f (𝟙 (Spec (CommRingCat.of S))) r) =
      Polarisation.baseScalar X'.f (𝟙 (Spec (CommRingCat.of S'))) (φ r) := by
    intro r
    show (b.appTop).hom ((pullback.snd X.f (𝟙 _)).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom r)) =
      (pullback.snd X'.f (𝟙 _)).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of S')).inv.hom (φ r))
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hb₂, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    congr 1
    have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
    exact (congrArg (fun k => (CommRingCat.Hom.hom k) r) this).symm
  have hTsmul : ∀ (r : S) (s : Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).obj X.pol, ⊤)),
      T (Polarisation.baseScalar X.f (𝟙 _) r • s) = Polarisation.baseScalar X'.f (𝟙 _) (φ r) • T s := by
    intro r s
    simp only [T]
    rw [Scheme.Modules.pullbackLocalSection_smul]
    refine (Scheme.Modules.Hom.app_smul c.hom _ _).trans ?_
    exact congrArg (fun x => x • T s) (hbapp r)

  have hφζ : (φ ζ) ^ (N + 1) = 1 := by rw [← map_pow, hζ, map_one]
  have hφζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - (φ ζ) ^ j) := by
    intro j hj hj'; have := (hζu j hj hj').map φ; simpa using this
  have hpowmod : ∀ m : ℕ, ζ ^ m = ζ ^ (m % (N + 1)) := by
    intro m; conv_lhs => rw [← Nat.mod_add_div m (N + 1), pow_add, pow_mul, hζ, one_pow, mul_one]
  let χS : (((i : Fin g) → ZMod (δ i)) →+ ZMod (N + 1)) → AddChar ((i : Fin g) → ZMod (δ i)) S := fun cc =>
    { toFun := fun hh => ζ ^ (cc hh).val
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by
        intro a a'
        simp only [map_add]
        rw [ZMod.val_add, ← hpowmod, pow_add] }
  have hχS : ∀ cc hh, χS cc hh = ζ ^ (cc hh).val := fun _ _ => rfl

  have hbs_mul : ∀ a a' : S', Polarisation.baseScalar X'.f (𝟙 (Spec (CommRingCat.of S'))) (a * a') =
      Polarisation.baseScalar X'.f (𝟙 _) a * Polarisation.baseScalar X'.f (𝟙 _) a' := by
    intro a a'; rw [← Polarisation.baseScalarHom_apply, map_mul]; rfl
  have hGbasis : Function.Bijective fun cc : ((i : Fin g) → ZMod (δ i)) → S' =>
      ∑ hh, Polarisation.baseScalar X'.f (𝟙 (Spec (CommRingCat.of S'))) (cc hh) • T (F.σ hh) := by
    have hFB := AlgebraicGeometry.FramedPolarisedAbelianScheme.bijective_sum_baseScalar_smul_of_eq_pullbackLocalSection_frame
      δ e X' σ' hσ'
    have hmulu : Function.Bijective fun cc : ((i : Fin g) → ZMod (δ i)) → S' => fun hh => cc hh * u := by
      obtain ⟨v, hv⟩ := hu
      refine Function.bijective_iff_has_inverse.mpr ⟨fun cc => fun hh => cc hh * ↑v⁻¹, ?_, ?_⟩
      · intro cc; funext hh; simp [← hv, mul_assoc]
      · intro cc; funext hh; simp [← hv, mul_assoc]
    have : (fun cc : ((i : Fin g) → ZMod (δ i)) → S' =>
        ∑ hh, Polarisation.baseScalar X'.f (𝟙 (Spec (CommRingCat.of S'))) (cc hh) • T (F.σ hh)) =
        (fun cc : ((i : Fin g) → ZMod (δ i)) → S' =>
          ∑ hh, Polarisation.baseScalar X'.f (𝟙 (Spec (CommRingCat.of S'))) (cc hh) • σ' hh) ∘
        (fun cc => fun hh => cc hh * u) := by
      funext cc
      simp only [Function.comp_apply, hTσ, smul_smul, hbs_mul]
    rw [this]
    exact hFB.comp hmulu
  have hDLA := fun χ' : AddChar ((i : Fin g) → ZMod (δ i)) S' =>
    AlgebraicGeometry.Polarisation.ThetaPt.exists_forall_act_eq_baseScalar_addChar_smul_of_forall_addMonoidHom X'.f X'.L X'.pol (𝟙 _) N (φ ζ) hφζ hφζu δ e (fun hh => T (F.σ hh))
      (fun cc => β (F.dualLift (χS cc)))
      (by
        intro cc hh
        rw [hTact, F.dualLift_act, hTsmul, hχS, map_pow])
      χ'
  let G : Polarisation.SchrodingerFrame X'.f X'.L X'.pol (𝟙 (Spec (CommRingCat.of S'))) δ :=
    { σ := fun hh => T (F.σ hh)
      basis := hGbasis
      lift := fun hh => β (F.lift hh)
      dualLift := fun χ' => (hDLA χ').choose
      lift_act := by intro hh hh'; rw [hTact, F.lift_act]
      dualLift_act := by intro χ' hh; exact (hDLA χ').choose_spec hh }

  obtain ⟨F', hF'σ, -, -⟩ :=
    AlgebraicGeometry.Polarisation.SchrodingerFrame.exists_sigma_eq_baseScalar_smul_of_isUnit G (↑hu.unit⁻¹ : S') (Units.isUnit _)
  refine ⟨F', fun i => ?_⟩
  rw [hF'σ, ← hσ' i]
  show Polarisation.baseScalar X'.f (𝟙 _) (↑hu.unit⁻¹ : S') • T (F.σ (e i)) = σ' (e i)
  rw [hTσ, smul_smul, ← hbs_mul, Units.inv_mul_of_eq hu.unit_spec, ← Polarisation.baseScalarHom_apply, map_one, one_smul]
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isPullback
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Polarisation.ThetaPt.instMul AlgebraicGeometry.Polarisation.ThetaPt.instPowInt AlgebraicGeometry.Polarisation.ThetaPt.instDiv AlgebraicGeometry.Polarisation.ThetaPt.instGroup AlgebraicGeometry.Polarisation.ThetaPt.instInv AlgebraicGeometry.Polarisation.ThetaPt.instOne AlgebraicGeometry.Polarisation.PtGrp.instGroup AlgebraicGeometry.Polarisation.ThetaPt.instPowNat CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_homMk GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instAddCommGroup GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instDistribMulAction GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instInhabited GoodReductionJacobian.RelativeGroupLaw.isIso_endKerStr_schemeHomOverId TateModule.instModule TateModule.instSMul GaloisRepAdic.instAddCommGroup GaloisRepAdic.instFree GaloisRepAdic.instFinite GaloisRepAdic.instModule ResidualGaloisRep.instModule ResidualGaloisRep.instModuleFinite ResidualGaloisRep.instAddCommGroup WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instFinite TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup
attribute [-instance] TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.Polarisation.ThetaPt.mul_pt AlgebraicGeometry.Polarisation.ThetaPt.ofScalar_pt AlgebraicGeometry.Polarisation.baseScalarHom_apply AlgebraicGeometry.Polarisation.ThetaPt.ofUnit_pt AlgebraicGeometry.Polarisation.translateIso_hom AlgebraicGeometry.Polarisation.ThetaPt.inv_pt AlgebraicGeometry.Polarisation.translateIso_inv AlgebraicGeometry.Polarisation.ThetaPt.one_pt AlgebraicGeometry.Scheme.Modules.fibration.autOfIso_hom_fiber AlgebraicGeometry.Scheme.Modules.fibration.autOfIso_hom_base AlgebraicGeometry.Scheme.Modules.homothety_app AlgebraicGeometry.Polarisation.ThetaPt.ptHom_apply AlgebraicGeometry.Scheme.Modules.fibration_map_toFunctor CategoryTheory.Pseudofunctor.CoGrothendieck.homMk_base CategoryTheory.Pseudofunctor.CoGrothendieck.isoMk_hom AlgebraicGeometry.RiemannForm.thetaGroup.pt_liftOfIso AlgebraicGeometry.RiemannForm.modulePair_fiber AlgebraicGeometry.RiemannForm.pt_levelLift AlgebraicGeometry.RiemannForm.modulePair_base AlgebraicGeometry.RiemannForm.thetaGroup.pt_apply AlgebraicGeometry.RiemannForm.translationIso_hom AlgebraicGeometry.Scheme.Modules.fibration_obj CategoryTheory.Pseudofunctor.CoGrothendieck.homMk_fiber AlgebraicGeometry.RiemannForm.ofUnitPt_toUnitPt AlgebraicGeometry.RiemannForm.toUnitPt_coe AlgebraicGeometry.RiemannForm.toUnitPt_ofUnitPt AlgebraicGeometry.RiemannForm.ofUnitPt_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.ofPoint_toPoint GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_map_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.torsionByEquiv_symm_apply_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_ofPoint GoodReductionJacobian.RelativeGroupLaw.AlgPoints.torsionByEquiv_apply_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.equivPoint_symm_apply GoodReductionJacobian.RelativeGroupLaw.AlgPoints.mapPoint_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_smul_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.equivPoint_apply NeronModelInfra.schemeHomOverNpow_succ NeronModelInfra.schemeHomOverNpow_zero NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left
attribute [-simp] NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe TateModule.smul_apply TateModule.coe_mulP TateModule.proj_apply TateModule.coe_add TateModule.coe_sub WeierstrassCurve.tateModuleRepOfBasis_V TateModule.coe_zero TateModule.rep_apply WeierstrassCurve.tateModuleRep_V WeierstrassCurve.tateModuleRepOfBasis_ρ_apply GaloisRep.padicIntToRingLevel_apply TateModule.coe_neg WeierstrassCurve.tateModuleRep_ρ_apply GaloisRepAdic.mk.injEq GaloisRepAdic.mk.sizeOf_spec GaloisRepAdic.Equiv.mk.sizeOf_spec GaloisRepAdic.Equiv.mk.injEq ResidualGaloisRep.mk.sizeOf_spec ResidualGaloisRep.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq ResidualGaloisRep.Equiv.mk.sizeOf_spec ResidualGaloisRep.Equiv.mk.injEq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0
attribute [-simp] TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.isThetaAdapted_of_isPullback
    {g N n : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (ζ : S) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S')
    (h : FramedPolarisedAbelianScheme.IsPullback φ X X') (hX : X.IsThetaAdapted δ e) :
    X'.IsThetaAdapted δ e := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isPullback.solution
end
