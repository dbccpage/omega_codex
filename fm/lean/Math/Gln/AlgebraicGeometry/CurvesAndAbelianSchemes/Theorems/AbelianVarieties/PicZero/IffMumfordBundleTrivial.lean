import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationPicZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidalBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.MumfordBundleSlice
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.DualMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RigidifiedLineBundles.PicardTrivialFromPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.SmoothPreconnected
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_inPicZero_iff_forall_nonempty_pullback_sliceAt_mumfordBundle_iso_unit

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    InPicZero f L M ↔
      ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, Nonempty ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L M) ≅ 𝟙_ ((pullback f (𝟙 (Spec (CommRingCat.of k)))).Modules)) := by
  obtain ⟨eMd⟩ := (Scheme.Modules.IsInvertible.dual_monoidalV2 hM).2
  constructor
  · rintro ⟨-, h⟩ x
    obtain ⟨ex⟩ := h x
    obtain ⟨eD⟩ := nonempty_pullback_sliceAt_mumfordBundle_iso_pullback_fst_translate_tensor_dual k f L M hM x
    exact ⟨eD ≪≫ (Scheme.Modules.pullback _).mapIso ((ex ⊗ᵢ Iso.refl _) ≪≫ eMd) ≪≫
      Scheme.Modules.pullbackTensorUnitObjIso _⟩
  · intro h
    refine ⟨hM, fun x => ?_⟩
    obtain ⟨es⟩ := h x
    obtain ⟨eD⟩ := nonempty_pullback_sliceAt_mumfordBundle_iso_pullback_fst_translate_tensor_dual k f L M hM x

    let p := pullback.fst f (𝟙 (Spec (CommRingCat.of k)))
    let s : A ⟶ pullback f (𝟙 (Spec (CommRingCat.of k))) := pullback.lift (𝟙 A) f (by simp)
    have hs : s ≫ p = 𝟙 A := pullback.lift_fst _ _ _
    let E : Scheme.Modules.pullback p ⋙ Scheme.Modules.pullback s ≅ 𝟭 A.Modules :=
      Scheme.Modules.pullbackComp s p ≪≫ Scheme.Modules.pullbackCongr hs ≪≫ Scheme.Modules.pullbackId A
    have e1 : (Scheme.Modules.pullback p).obj
        ((Scheme.Modules.pullback (L.translate x)).obj M ⊗ Scheme.Modules.dual M) ≅ 𝟙_ _ := eD.symm ≪≫ es
    have e2 : (Scheme.Modules.pullback (L.translate x)).obj M ⊗ Scheme.Modules.dual M ≅ 𝟙_ A.Modules :=
      (E.app _).symm ≪≫ (Scheme.Modules.pullback s).mapIso e1 ≪≫ Scheme.Modules.pullbackTensorUnitObjIso s
    have eDM : Scheme.Modules.dual M ⊗ M ≅ 𝟙_ A.Modules := (β_ _ _) ≪≫ eMd
    exact ⟨(ρ_ _).symm ≪≫ (Iso.refl _ ⊗ᵢ eDM.symm) ≪≫ (α_ _ _ _).symm ≪≫ (e2 ⊗ᵢ Iso.refl M) ≪≫ λ_ M⟩
end S_AlgebraicGeometry_Polarisation_inPicZero_iff_forall_nonempty_pullback_sliceAt_mumfordBundle_iso_unit
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.inPicZero_iff_forall_nonempty_pullback_sliceAt_mumfordBundle_iso_unit
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    InPicZero f L M ↔
      ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, Nonempty ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L M) ≅ 𝟙_ ((pullback f (𝟙 (Spec (CommRingCat.of k)))).Modules)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_inPicZero_iff_forall_nonempty_pullback_sliceAt_mumfordBundle_iso_unit.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_inPicZero_iff_nonempty_mumfordBundle_iso_unit
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace PicZeroMumford

p2m_open "GoodReductionJacobian AlgebraicGeometry.Polarisation AlgebraicGeometry.RelPicard CategoryTheory.MonoidalCategory"

variable {k : Type} [Field k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)

theorem triv_of_isInvertible_field (N : (Spec (CommRingCat.of k)).Modules) (hN : Scheme.Modules.IsInvertible N) :
    Nonempty (N ≅ 𝟙_ (Spec (CommRingCat.of k)).Modules) := by
  obtain ⟨U, hU, ⟨e⟩⟩ := hN.1 default
  have hall : ∀ p : ↥(Spec (CommRingCat.of k)), p ∈ U := fun p => by rw [Subsingleton.elim p default]; exact hU
  let s : Spec (CommRingCat.of k) ⟶ (U : Scheme.{0}) :=
    IsOpenImmersion.lift U.ι (𝟙 _) (by rintro p ⟨q, rfl⟩; rw [Scheme.Opens.range_ι]; exact hall _)
  have hs : s ≫ U.ι = 𝟙 _ := IsOpenImmersion.lift_fac _ _ _
  exact ⟨((Scheme.Modules.pullbackId _).app N).symm ≪≫ ((Scheme.Modules.pullbackCongr hs).app N).symm ≪≫
    ((Scheme.Modules.pullbackComp s U.ι).app N).symm ≪≫ (Scheme.Modules.pullback s).mapIso e ≪≫
    Scheme.Modules.pullbackUnitIso s⟩

set_option maxHeartbeats 6400000 in
theorem main (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f) [IsAlgClosed k]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    InPicZero f L M ↔ Nonempty (mumfordBundle f L M ≅ 𝟙_ (pullback f f).Modules) := by
  have hslice := AlgebraicGeometry.Polarisation.inPicZero_iff_forall_nonempty_pullback_sliceAt_mumfordBundle_iso_unit
    k f L M hM

  have hbcs : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, baseChangeSnd f x = sliceAt f x := by
    intro x
    apply pullback.hom_ext
    · simp [baseChangeSnd, sliceAt, pullback.map]
    · simp [baseChangeSnd, sliceAt, pullback.map]
  constructor
  swap
  ·
    rintro ⟨Λe⟩
    exact hslice.mpr fun x => ⟨(Scheme.Modules.pullback (sliceAt f x)).mapIso Λe ≪≫
      Scheme.Modules.pullbackTensorUnitObjIso (sliceAt f x)⟩
  intro hP
  have hsl := hslice.mp hP

  haveI : IsProper f := hA.proper
  haveI : Smooth f := hA.smooth
  haveI : ConnectedSpace ↥A := by
    have h := hA.connectedFibres default
    have huniv : f.base ⁻¹' {default} = Set.univ := by
      ext a; simp [Subsingleton.elim (f.base a) default]
    rw [huniv] at h
    exact connectedSpace_iff_univ.mpr h
  haveI : IsIntegral A := AlgebraicGeometry.isIntegral_of_smooth_of_preconnectedSpace f

  let e₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := L.one (𝟙 (Spec (CommRingCat.of k)))
  let Mv := Scheme.Modules.dual M
  have hMv : Scheme.Modules.IsInvertible Mv := (AlgebraicGeometry.Scheme.Modules.IsInvertible.dual_monoidalV2 hM).1
  obtain ⟨D⟩ := (AlgebraicGeometry.Scheme.Modules.IsInvertible.dual_monoidalV2 hM).2

  have hΛ : Scheme.Modules.IsInvertible (mumfordBundle f L M) :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.tensor_monoidalV2 (hM.pullback _)
      (AlgebraicGeometry.Scheme.Modules.IsInvertible.tensor_monoidalV2 (hMv.pullback _) (hMv.pullback _))

  let r : A ⟶ pullback f f := rigSection f f e₀
  have hr1 : r ≫ pullback.fst f f = f ≫ e₀.1 := pullback.lift_fst _ _ _
  have hr2 : r ≫ pullback.snd f f = 𝟙 A := pullback.lift_snd _ _ _
  have hrf : r ≫ (pullback.fst f f ≫ f) = f := by
    rw [← Category.assoc, hr1, Category.assoc, e₀.2, Category.comp_id]
  have hradd : r ≫ addMor f L = 𝟙 A := by
    have h := congrArg Subtype.val (L.mul_natural (pullback.fst f f ≫ f) f r hrf
      ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩)
    have h0 := L.one_natural (𝟙 (Spec (CommRingCat.of k))) f f (Category.comp_id f)
    have h1 : schemeHomOverComp r hrf (⟨pullback.fst f f, rfl⟩ : SchemeHomOver (pullback.fst f f ≫ f) f) = L.one f := by
      rw [← h0]; exact Subtype.ext hr1
    have h2 : schemeHomOverComp r hrf (⟨pullback.snd f f, pullback.condition.symm⟩ :
        SchemeHomOver (pullback.fst f f ≫ f) f) = idPt f := Subtype.ext hr2
    rw [h1, h2, L.one_mul] at h
    exact h
  obtain ⟨T0⟩ := triv_of_isInvertible_field ((Scheme.Modules.pullback e₀.1).obj Mv) (hMv.pullback e₀.1)
  let R1 : (Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback (addMor f L)).obj M) ≅ M :=
    (Scheme.Modules.pullbackComp r (addMor f L)).app M ≪≫ (Scheme.Modules.pullbackCongr hradd).app M ≪≫
      (Scheme.Modules.pullbackId A).app M
  let R2 : (Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback (pullback.fst f f)).obj Mv) ≅ 𝟙_ A.Modules :=
    (Scheme.Modules.pullbackComp r (pullback.fst f f)).app Mv ≪≫ (Scheme.Modules.pullbackCongr hr1).app Mv ≪≫
      ((Scheme.Modules.pullbackComp f e₀.1).app Mv).symm ≪≫ (Scheme.Modules.pullback f).mapIso T0 ≪≫
      Scheme.Modules.pullbackTensorUnitObjIso f
  let R3 : (Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback (pullback.snd f f)).obj Mv) ≅ Mv :=
    (Scheme.Modules.pullbackComp r (pullback.snd f f)).app Mv ≪≫ (Scheme.Modules.pullbackCongr hr2).app Mv ≪≫
      (Scheme.Modules.pullbackId A).app Mv
  have hrig : Nonempty ((Scheme.Modules.pullback r).obj (mumfordBundle f L M) ≅ SheafOfModules.unit A.ringCatSheaf) := by
    refine ⟨?_⟩
    change (Scheme.Modules.pullback r).obj (_ ⊗ (_ ⊗ _)) ≅ 𝟙_ A.Modules
    exact Scheme.Modules.pullbackTensorObjIso r _ _ ≪≫ (R1 ⊗ᵢ (Scheme.Modules.pullbackTensorObjIso r _ _)) ≪≫
      (Iso.refl _ ⊗ᵢ (R2 ⊗ᵢ R3)) ≪≫ (Iso.refl _ ⊗ᵢ λ_ _) ≪≫ D
  let RLB : RigidifiedLineBundle f e₀ f := ⟨mumfordBundle f L M, hΛ, hrig⟩

  have hpts : ∀ τ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      Nonempty ((RLB.pullbackAlong τ).L ≅ SheafOfModules.unit (pullback f (𝟙 (Spec (CommRingCat.of k)))).ringCatSheaf) := by
    intro τ
    obtain ⟨eτ⟩ := hsl τ
    exact ⟨(Scheme.Modules.pullbackCongr (hbcs τ)).app _ ≪≫ eτ⟩
  obtain ⟨eΛ⟩ := AlgebraicGeometry.RelPicard.RigidifiedLineBundle.nonempty_iso_unit_of_forall_pullbackAlong_point
    k f e₀ f RLB hpts
  exact ⟨eΛ⟩

end PicZeroMumford

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    InPicZero f L M ↔ Nonempty (mumfordBundle f L M ≅ 𝟙_ (pullback f f).Modules) :=
  PicZeroMumford.main L hc hA M hM
end S_AlgebraicGeometry_Polarisation_inPicZero_iff_nonempty_mumfordBundle_iso_unit
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free
attribute [-instance] CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup
attribute [-instance] ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.inPicZero_iff_nonempty_mumfordBundle_iso_unit
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    InPicZero f L M ↔ Nonempty (mumfordBundle f L M ≅ 𝟙_ (pullback f f).Modules) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_inPicZero_iff_nonempty_mumfordBundle_iso_unit.solution
end
