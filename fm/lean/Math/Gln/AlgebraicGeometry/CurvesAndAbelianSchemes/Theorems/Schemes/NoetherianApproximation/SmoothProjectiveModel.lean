import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NoetherianApproximation.FinitePresentationModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.SeparatedFiniteTypeModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.ProperFiniteTypeModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.FinitelyGeneratedSubalgebraDescent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NoetherianApproximation.GeometricallyConnectedModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.FramedPolarisedAbelianScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NoetherianApproximation.DescendFinitelyManyMorphisms
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.ClosedImmersionQuasiCompactModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChange
section
namespace FermatProofs.S_AlgebraicGeometry_geometricallyConnected_of_forall_connectedSpace_pullback_of_isAlgClosed

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (h : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : R →+* k),
      ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x)))) :
    GeometricallyConnected f := by
  refine ⟨(geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms).2 fun K _ _ => ?_⟩

  let k := AlgebraicClosure K
  let x : R →+* k := (algebraMap K k).comp (algebraMap R K)
  let a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of K) := Spec.map (CommRingCat.ofHom (algebraMap K k))
  let b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have hx : Spec.map (CommRingCat.ofHom x) = a ≫ b := by
    simp only [x, a, b, CommRingCat.ofHom_comp, Spec.map_comp]
  haveI hk : ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) := h k x

  let p : pullback f (Spec.map (CommRingCat.ofHom x)) ⟶ pullback f b :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ a) (by rw [pullback.condition, hx, Category.assoc])
  have hp : IsPullback p (pullback.snd f (Spec.map (CommRingCat.ofHom x))) (pullback.snd f b) a := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f b)
    rw [pullback.lift_fst, ← hx]
    exact IsPullback.of_hasPullback f _
  haveI : Surjective a := by
    haveI : Subsingleton ↥(Spec (CommRingCat.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
    infer_instance
  haveI : Surjective p := MorphismProperty.of_isPullback hp.flip inferInstance

  rw [connectedSpace_iff_univ, ← Set.range_eq_univ.mpr p.surjective]
  exact isConnected_range p.continuous
end S_AlgebraicGeometry_geometricallyConnected_of_forall_connectedSpace_pullback_of_isAlgClosed
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
theorem AlgebraicGeometry.geometricallyConnected_of_forall_connectedSpace_pullback_of_isAlgClosed
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (h : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : R →+* k),
      ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x)))) :
    GeometricallyConnected f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_geometricallyConnected_of_forall_connectedSpace_pullback_of_isAlgClosed.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_smooth_isProper_geometricallyConnected
attribute [-instance] IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module
attribute [-instance] CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup
attribute [-instance] ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply
attribute [-simp] CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec
attribute [-simp] DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace NoethModel17

section Compare

variable {R₁ : Type u} [CommRing R₁] {L : Type u} [CommRing L] [Algebra R₁ L] (T : Subalgebra R₁ L)
  {A₁ : Scheme.{u}} (f₁ : A₁ ⟶ Spec (CommRingCat.of R₁))

theorem specMap_val_comp :
    Spec.map (CommRingCat.ofHom T.val.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R₁ ↥T)) =
      Spec.map (CommRingCat.ofHom (algebraMap R₁ L)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl

theorem exists_transition :
    ∃ r : pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap R₁ L))) ⟶
        pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap R₁ ↥T))),
      r ≫ pullback.fst f₁ _ = pullback.fst f₁ _ ∧
      r ≫ pullback.snd f₁ _ = pullback.snd f₁ _ ≫ Spec.map (CommRingCat.ofHom T.val.toRingHom) :=
  ⟨pullback.lift (pullback.fst f₁ _) (pullback.snd f₁ _ ≫ Spec.map (CommRingCat.ofHom T.val.toRingHom))
      (by rw [Category.assoc, specMap_val_comp]; exact pullback.condition),
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

variable {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of L)} (π : X ⟶ A₁)
  (hπ : IsPullback π p f₁ (Spec.map (CommRingCat.ofHom (algebraMap R₁ L))))

theorem isPullback_comp_transition
    (r : pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap R₁ L))) ⟶
        pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap R₁ ↥T))))
    (hr_fst : r ≫ pullback.fst f₁ _ = pullback.fst f₁ _)
    (hr_snd : r ≫ pullback.snd f₁ _ = pullback.snd f₁ _ ≫ Spec.map (CommRingCat.ofHom T.val.toRingHom)) :
    IsPullback (hπ.isoPullback.hom ≫ r) p (pullback.snd f₁ (Spec.map (CommRingCat.ofHom (algebraMap R₁ ↥T))))
      (Spec.map (CommRingCat.ofHom T.val.toRingHom)) := by
  have hg_fst : (hπ.isoPullback.hom ≫ r) ≫ pullback.fst f₁ _ = π := by
    rw [Category.assoc, hr_fst, hπ.isoPullback_hom_fst]
  have hg_snd : (hπ.isoPullback.hom ≫ r) ≫ pullback.snd f₁ _ = p ≫ Spec.map (CommRingCat.ofHom T.val.toRingHom) := by
    rw [Category.assoc, hr_snd, ← Category.assoc, hπ.isoPullback_hom_snd]
  refine IsPullback.of_right (h₁₂ := pullback.fst f₁ _) (h₂₂ := Spec.map (CommRingCat.ofHom (algebraMap R₁ ↥T))) (v₁₃ := f₁)
    ?_ hg_snd (IsPullback.of_hasPullback f₁ _)
  rw [hg_fst, specMap_val_comp]; exact hπ

end Compare

theorem fg_restrictScalars {L : Type u} [CommRing L] (R₁ : Subalgebra ℤ L) (T : Subalgebra ↥R₁ L)
    (h₁ : R₁.FG) (h₂ : T.FG) : (T.restrictScalars ℤ).FG := by
  have i1 : Algebra.FiniteType ℤ ↥R₁ := (Subalgebra.fg_iff_finiteType _).1 h₁
  have i2 : Algebra.FiniteType ↥R₁ ↥T := (Subalgebra.fg_iff_finiteType _).1 h₂
  have i3 : Algebra.FiniteType ℤ ↥T := Algebra.FiniteType.trans i1 i2
  exact (Subalgebra.fg_iff_finiteType (T.restrictScalars ℤ)).2 i3

theorem isNoetherianRing_of_fg {L : Type u} [CommRing L] (R : Subalgebra ℤ L) (hR : R.FG) : IsNoetherianRing ↥R := by
  haveI : Algebra.FiniteType ℤ ↥R := (Subalgebra.fg_iff_finiteType _).1 hR
  exact Algebra.FiniteType.isNoetherianRing ℤ ↥R

variable {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S))

theorem prop_snd_of_isPullback (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {R : Type u} [CommRing R] [Algebra R S] {X : Scheme.{u}} {f₁ : X ⟶ Spec (CommRingCat.of R)} {c : Z ⟶ X}
    (hc : IsPullback c f f₁ (Spec.map (CommRingCat.ofHom (algebraMap R S)))) (hf : P f) :
    P (pullback.snd f₁ (Spec.map (CommRingCat.ofHom (algebraMap R S)))) := by
  have h : pullback.snd f₁ (Spec.map (CommRingCat.ofHom (algebraMap R S))) = hc.isoPullback.inv ≫ f := by
    rw [Iso.eq_inv_comp, hc.isoPullback_hom_snd]
  rw [h]
  exact (MorphismProperty.cancel_left_of_respectsIso P _ _).2 hf

theorem prop_snd (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] {X Y W : Scheme.{u}}
    (f₁ : X ⟶ W) (g : Y ⟶ W) (hP : P f₁) : P (pullback.snd f₁ g) :=
  MorphismProperty.pullback_snd _ _ hP

def IsModel (R : Subalgebra ℤ S) {X : Scheme.{u}} (f₁ : X ⟶ Spec (CommRingCat.of ↥R)) (c : Z ⟶ X) : Prop :=
  IsPullback c f f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥R S)))

theorem step (R : Subalgebra ℤ S) {X : Scheme.{u}} (f₁ : X ⟶ Spec (CommRingCat.of ↥R)) (c : Z ⟶ X)
    (hc : IsModel f R f₁ c) (T : Subalgebra ↥R S) :
    ∃ c' : Z ⟶ pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥R ↥T))),
      IsModel f (T.restrictScalars ℤ)
        (pullback.snd f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥R ↥T))) :
          pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥R ↥T))) ⟶ Spec (CommRingCat.of ↥(T.restrictScalars ℤ))) c' := by
  obtain ⟨r, hr₁, hr₂⟩ := exists_transition T f₁
  exact ⟨_, isPullback_comp_transition T f₁ c hc r hr₁ hr₂⟩

theorem stage_sep (R : Subalgebra ℤ S) (hR : R.FG) {X : Scheme.{u}} (f₁ : X ⟶ Spec (CommRingCat.of ↥R)) (c : Z ⟶ X)
    (hc : IsModel f R f₁ c) [QuasiCompact f₁] [QuasiSeparated f₁] [LocallyOfFinitePresentation f₁] [IsSeparated f] :
    ∃ (R' : Subalgebra ℤ S) (_ : R'.FG) (X' : Scheme.{u}) (f' : X' ⟶ Spec (CommRingCat.of ↥R')) (c' : Z ⟶ X'),
      IsModel f R' f' c' ∧ IsSeparated f' ∧ QuasiCompact f' ∧ LocallyOfFinitePresentation f' := by
  haveI : IsSeparated (pullback.snd f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥R S)))) :=
    prop_snd_of_isPullback f @IsSeparated hc inferInstance
  obtain ⟨T, hT, -, hT'⟩ := AlgebraicGeometry.IsSeparated.exists_fg_subalgebra_of_isSeparated_pullback_snd (A := S) f₁ (∅ : Finset S)
  obtain ⟨c', hc'⟩ := step f R f₁ c hc T
  exact ⟨T.restrictScalars ℤ, fg_restrictScalars R T hR hT, _, _, c', hc', hT',
    prop_snd @QuasiCompact f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥R ↥T))) inferInstance,
    prop_snd @LocallyOfFinitePresentation f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥R ↥T))) inferInstance⟩

theorem stage_proper (R : Subalgebra ℤ S) (hR : R.FG) {X : Scheme.{u}} (f₁ : X ⟶ Spec (CommRingCat.of ↥R)) (c : Z ⟶ X)
    (hc : IsModel f R f₁ c) [IsSeparated f₁] [QuasiCompact f₁] [LocallyOfFinitePresentation f₁] [IsProper f] :
    ∃ (R' : Subalgebra ℤ S) (_ : R'.FG) (X' : Scheme.{u}) (f' : X' ⟶ Spec (CommRingCat.of ↥R')) (c' : Z ⟶ X'),
      IsModel f R' f' c' ∧ IsProper f' ∧ LocallyOfFinitePresentation f' := by
  haveI : IsNoetherianRing ↥R := isNoetherianRing_of_fg R hR
  haveI : IsProper (pullback.snd f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥R S)))) :=
    prop_snd_of_isPullback f @IsProper hc inferInstance
  obtain ⟨T, hT, -, hT'⟩ := AlgebraicGeometry.IsProper.exists_fg_subalgebra_of_isProper_pullback_snd (A := S) f₁ (∅ : Finset S)
  obtain ⟨c', hc'⟩ := step f R f₁ c hc T
  exact ⟨T.restrictScalars ℤ, fg_restrictScalars R T hR hT, _, _, c', hc', hT',
    prop_snd @LocallyOfFinitePresentation f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥R ↥T))) inferInstance⟩

theorem stage_smooth (R : Subalgebra ℤ S) (hR : R.FG) {X : Scheme.{u}} (f₁ : X ⟶ Spec (CommRingCat.of ↥R)) (c : Z ⟶ X)
    (hc : IsModel f R f₁ c) [IsProper f₁] [LocallyOfFinitePresentation f₁] [Smooth f] :
    ∃ (R' : Subalgebra ℤ S) (_ : R'.FG) (X' : Scheme.{u}) (f' : X' ⟶ Spec (CommRingCat.of ↥R')) (c' : Z ⟶ X'),
      IsModel f R' f' c' ∧ IsProper f' ∧ Smooth f' := by
  haveI : Smooth (pullback.snd f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥R S)))) :=
    prop_snd_of_isPullback f @Smooth hc inferInstance
  obtain ⟨T, hT, -, hT'⟩ := AlgebraicGeometry.Smooth.exists_fg_subalgebra_of_smooth_pullback_snd (A := S) f₁ (∅ : Finset S)
  obtain ⟨c', hc'⟩ := step f R f₁ c hc T
  exact ⟨T.restrictScalars ℤ, fg_restrictScalars R T hR hT, _, _, c', hc',
    prop_snd @IsProper f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥R ↥T))) inferInstance, hT'⟩

theorem stage_gc (R : Subalgebra ℤ S) (hR : R.FG) {X : Scheme.{u}} (f₁ : X ⟶ Spec (CommRingCat.of ↥R)) (c : Z ⟶ X)
    (hc : IsModel f R f₁ c) [IsProper f₁] [Smooth f₁] [GeometricallyConnected f] :
    ∃ (R' : Subalgebra ℤ S) (_ : R'.FG) (X' : Scheme.{u}) (f' : X' ⟶ Spec (CommRingCat.of ↥R')) (c' : Z ⟶ X'),
      IsModel f R' f' c' ∧ IsProper f' ∧ Smooth f' ∧ GeometricallyConnected f' := by
  haveI : IsNoetherianRing ↥R := isNoetherianRing_of_fg R hR
  haveI : GeometricallyConnected (pullback.snd f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥R S)))) :=
    prop_snd_of_isPullback f @GeometricallyConnected hc inferInstance
  obtain ⟨T, hT, -, hT'⟩ := AlgebraicGeometry.GeometricallyConnected.exists_fg_subalgebra_of_geometricallyConnected_pullback_snd (A := S) f₁ (∅ : Finset S)
  obtain ⟨c', hc'⟩ := step f R f₁ c hc T
  exact ⟨T.restrictScalars ℤ, fg_restrictScalars R T hR hT, _, _, c', hc',
    prop_snd @IsProper f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥R ↥T))) inferInstance,
    prop_snd @Smooth f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥R ↥T))) inferInstance, hT'⟩

attribute [local instance] ULift.algebra' in

theorem stage0 [QuasiCompact f] [QuasiSeparated f] [LocallyOfFinitePresentation f] :
    ∃ (R' : Subalgebra ℤ S) (_ : R'.FG) (X' : Scheme.{u}) (f' : X' ⟶ Spec (CommRingCat.of ↥R')) (c' : Z ⟶ X'),
      IsModel f R' f' c' ∧ QuasiCompact f' ∧ QuasiSeparated f' ∧ LocallyOfFinitePresentation f' := by
  obtain ⟨T, hT, -, X', f', c', hlfp, hqc, hqs, hc'⟩ :=
    AlgebraicGeometry.exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation (A₀ := ULift.{u} ℤ) (A := S) f (∅ : Finset S)
  have i1 : Algebra.FiniteType ℤ (ULift.{u} ℤ) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId ℤ (ULift.{u} ℤ)) (fun x => ⟨x.down, rfl⟩)
  have i2 : Algebra.FiniteType (ULift.{u} ℤ) ↥T := (Subalgebra.fg_iff_finiteType _).1 hT
  have i3 : Algebra.FiniteType ℤ ↥T := Algebra.FiniteType.trans i1 i2
  exact ⟨T.restrictScalars ℤ, (Subalgebra.fg_iff_finiteType (T.restrictScalars ℤ)).2 i3, X', f', c', hc', hqc, hqs, hlfp⟩

end NoethModel17

open NoethModel17 in
theorem solution
    {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S))
    (hsm : Smooth f) (hpr : IsProper f)
    (hconn : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
      ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x)))) :
    ∃ (S₁ : Subalgebra ℤ S) (_ : S₁.FG) (Z₁ : Scheme.{u}) (f₁ : Z₁ ⟶ Spec (CommRingCat.of ↥S₁)) (g₁ : Z ⟶ Z₁),
      IsPullback g₁ f f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥S₁ S))) ∧
      Smooth f₁ ∧ IsProper f₁ ∧ GeometricallyConnected f₁ := by
  haveI := hsm
  haveI := hpr
  haveI : GeometricallyConnected f :=
    AlgebraicGeometry.geometricallyConnected_of_forall_connectedSpace_pullback_of_isAlgClosed f hconn

  obtain ⟨R₀, hR₀, X₀, f₀, c₀, hc₀, hqc₀, hqs₀, hlfp₀⟩ := stage0 f
  haveI := hlfp₀; haveI := hqc₀; haveI := hqs₀

  obtain ⟨R₁, hR₁, X₁, f₁, c₁, hc₁, hsep₁, hqc₁, hlfp₁⟩ := stage_sep f R₀ hR₀ f₀ c₀ hc₀
  haveI := hsep₁; haveI := hqc₁; haveI := hlfp₁

  obtain ⟨R₂, hR₂, X₂, f₂, c₂, hc₂, hpr₂, hlfp₂⟩ := stage_proper f R₁ hR₁ f₁ c₁ hc₁
  haveI := hpr₂; haveI := hlfp₂

  obtain ⟨R₃, hR₃, X₃, f₃, c₃, hc₃, hpr₃, hsm₃⟩ := stage_smooth f R₂ hR₂ f₂ c₂ hc₂
  haveI := hpr₃; haveI := hsm₃

  obtain ⟨R₄, hR₄, X₄, f₄, c₄, hc₄, hpr₄, hsm₄, hgc₄⟩ := stage_gc f R₃ hR₃ f₃ c₃ hc₃
  exact ⟨R₄, hR₄, X₄, f₄, c₄, hc₄, hsm₄, hpr₄, hgc₄⟩
end S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_smooth_isProper_geometricallyConnected
end FermatProofs
end
section
attribute [-instance] IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module
attribute [-instance] CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup
attribute [-instance] ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply
attribute [-simp] CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec
attribute [-simp] DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
theorem AlgebraicGeometry.exists_fg_subalgebra_isPullback_smooth_isProper_geometricallyConnected
    {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S))
    (hsm : Smooth f) (hpr : IsProper f)
    (hconn : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
      ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x)))) :
    ∃ (S₁ : Subalgebra ℤ S) (_ : S₁.FG) (Z₁ : Scheme.{u}) (f₁ : Z₁ ⟶ Spec (CommRingCat.of ↥S₁)) (g₁ : Z ⟶ Z₁),
      IsPullback g₁ f f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥S₁ S))) ∧
      Smooth f₁ ∧ IsProper f₁ ∧ GeometricallyConnected f₁ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_smooth_isProper_geometricallyConnected.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_smooth_isProper_of_isClosedImmersion_proj_of_isPullback
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace SmoothProperProjectiveModel

theorem locallyOfFinitePresentation_of_isNoetherianRing {R : CommRingCat.{u}} [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec R) [LocallyOfFiniteType f] : LocallyOfFinitePresentation f := by
  rw [HasRingHomProperty.iff_of_source_openCover (P := @LocallyOfFinitePresentation) X.affineCover]
  intro i
  have h : ((X.affineCover.f i ≫ f).appTop).hom.FiniteType :=
    (HasRingHomProperty.iff_of_source_openCover (P := @LocallyOfFiniteType) X.affineCover).1 inferInstance i
  haveI : IsNoetherianRing ↑(Γ(Spec R, ⊤)) :=
    isNoetherianRing_of_ringEquiv R (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  exact RingHom.FinitePresentation.of_finiteType.1 h

section Transition

variable {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A] (T : Subalgebra A₀ A)
  {X : Scheme.{u}} (w : X ⟶ Spec (CommRingCat.of A₀))

theorem specMap_algebraMap_comp :
    Spec.map (CommRingCat.ofHom (algebraMap ↥T A)) ≫ Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T)) =
      Spec.map (CommRingCat.ofHom (algebraMap A₀ A)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 1

theorem exists_transition :
    ∃ q : pullback w (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ⟶ pullback w (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))),
      q ≫ pullback.fst w _ = pullback.fst w _ ∧
      q ≫ pullback.snd w _ = pullback.snd w _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥T A)) :=
  ⟨pullback.lift (pullback.fst w _) (pullback.snd w _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥T A)))
      (by rw [Category.assoc, specMap_algebraMap_comp]; exact pullback.condition),
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

theorem isPullback_comp_transition {Z : Scheme.{u}} {f : Z ⟶ Spec (CommRingCat.of A)} (r : Z ⟶ X)
    (hr : IsPullback r f w (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))))
    (q : pullback w (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ⟶ pullback w (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))))
    (hq_fst : q ≫ pullback.fst w _ = pullback.fst w _)
    (hq_snd : q ≫ pullback.snd w _ = pullback.snd w _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) :
    IsPullback (hr.isoPullback.hom ≫ q) f (pullback.snd w (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))))
      (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) := by
  have h1 : (hr.isoPullback.hom ≫ q) ≫ pullback.fst w _ = r := by rw [Category.assoc, hq_fst, hr.isoPullback_hom_fst]
  have h2 : (hr.isoPullback.hom ≫ q) ≫ pullback.snd w _ = f ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥T A)) := by
    rw [Category.assoc, hq_snd, ← Category.assoc, hr.isoPullback_hom_snd]
  refine IsPullback.of_right (h₁₂ := pullback.fst w _) (h₂₂ := Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))) (v₁₃ := w)
    ?_ h2 (IsPullback.of_hasPullback w _)
  rw [h1, specMap_algebraMap_comp]; exact hr

end Transition

theorem stage_frame
    {A₀ : Type u} [CommRing A₀] [IsNoetherianRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {Z₁ : Scheme.{u}} (f₁ : Z₁ ⟶ Spec (CommRingCat.of A₀)) [IsProper f₁]
    (N : ℕ) {Z : Scheme.{u}} {f : Z ⟶ Spec (CommRingCat.of A)} (g₁ : Z ⟶ Z₁)
    (hg₁ : IsPullback g₁ f f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))))
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) (hι : ι ≫ ProjSpace.π A N = f)
    (ε : Spec (CommRingCat.of A) ⟶ Z) (hε : ε ≫ f = 𝟙 _) :
    ∃ (T : Subalgebra A₀ A) (_ : T.FG)
      (m : pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))) ⟶
        pullback (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))))
      (_ : m ≫ pullback.snd _ _ = pullback.snd _ _)
      (σ : Spec (CommRingCat.of ↥T) ⟶ pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))))
      (_ : σ ≫ pullback.snd f₁ _ = 𝟙 _)
      (r : Z ⟶ pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))))
      (_ : IsPullback r f (pullback.snd f₁ _) (Spec.map (CommRingCat.ofHom (algebraMap ↥T A)))),
      ι ≫ ProjSpace.map A₀ A N = r ≫ m ≫ pullback.fst _ _ ∧ ε ≫ r = Spec.map (CommRingCat.ofHom (algebraMap ↥T A)) ≫ σ := by
  classical
  haveI : LocallyOfFinitePresentation (ProjSpace.π A₀ N) := locallyOfFinitePresentation_of_isNoetherianRing _
  haveI : LocallyOfFinitePresentation f₁ := locallyOfFinitePresentation_of_isNoetherianRing _
  have hP := ProjSpace.isPullback_map A₀ A N

  let gT : pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ⟶
      pullback (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) :=
    hg₁.isoPullback.inv ≫ ι ≫ hP.isoPullback.hom
  have hgT : gT ≫ pullback.snd _ _ = pullback.snd _ _ := by
    simp only [gT, Category.assoc, IsPullback.isoPullback_hom_snd, hι]
    rw [Iso.inv_comp_eq, IsPullback.isoPullback_hom_snd]
  have hgS_w : (pullback.snd (𝟙 (Spec (CommRingCat.of A₀))) (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ≫ ε ≫ g₁) ≫ f₁ =
      pullback.snd (𝟙 _) (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ≫ Spec.map (CommRingCat.ofHom (algebraMap A₀ A)) := by
    rw [Category.assoc, Category.assoc, hg₁.w, ← Category.assoc ε, hε, Category.id_comp]
  let gS : pullback (𝟙 (Spec (CommRingCat.of A₀))) (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ⟶
      pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) :=
    pullback.lift (pullback.snd _ _ ≫ ε ≫ g₁) (pullback.snd _ _) hgS_w
  have hgS : gS ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _

  let X₁ : Bool → Scheme.{u} := fun b => cond b Z₁ (Spec (CommRingCat.of A₀))
  let X₂ : Bool → Scheme.{u} := fun b => cond b (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A₀)) Z₁
  let F₁ : ∀ b, X₁ b ⟶ Spec (CommRingCat.of A₀) := fun b => match b with | true => f₁ | false => 𝟙 _
  let F₂ : ∀ b, X₂ b ⟶ Spec (CommRingCat.of A₀) := fun b => match b with | true => ProjSpace.π A₀ N | false => f₁
  let G : ∀ b, pullback (F₁ b) (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ⟶
      pullback (F₂ b) (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) := fun b => match b with | true => gT | false => gS
  have iqc : QuasiCompact f₁ := inferInstance
  have iqs : QuasiSeparated f₁ := inferInstance
  have iqc1 : QuasiCompact (𝟙 (Spec (CommRingCat.of A₀))) := inferInstance
  have iqs1 : QuasiSeparated (𝟙 (Spec (CommRingCat.of A₀))) := inferInstance
  have ilfpP : LocallyOfFinitePresentation (ProjSpace.π A₀ N) := inferInstance
  have ilfp1 : LocallyOfFinitePresentation f₁ := inferInstance
  haveI : ∀ b, QuasiCompact (F₁ b) := fun b => match b with | true => iqc | false => iqc1
  haveI : ∀ b, QuasiSeparated (F₁ b) := fun b => match b with | true => iqs | false => iqs1
  haveI : ∀ b, LocallyOfFinitePresentation (F₂ b) := fun b => match b with | true => ilfpP | false => ilfp1
  have hG : ∀ b, G b ≫ pullback.snd (F₂ b) _ = pullback.snd (F₁ b) _ := fun b => by
    cases b
    · exact hgS
    · exact hgT
  obtain ⟨T, hTfg, -, g₀, hg₀, hcompat⟩ :=
    AlgebraicGeometry.exists_fg_subalgebra_forall_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
      (A₀ := A₀) (A := A) F₁ F₂ G hG ∅

  obtain ⟨qZ, hqZ_fst, hqZ_snd⟩ := exists_transition T f₁
  obtain ⟨qP, hqP_fst, hqP_snd⟩ := exists_transition T (ProjSpace.π A₀ N)
  obtain ⟨qS, hqS_fst, hqS_snd⟩ := exists_transition T (𝟙 (Spec (CommRingCat.of A₀)))
  have hr := isPullback_comp_transition T f₁ g₁ hg₁ qZ hqZ_fst hqZ_snd

  let m : pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))) ⟶
      pullback (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))) := g₀ true
  have hm : m ≫ pullback.snd _ _ = pullback.snd _ _ := hg₀ true
  let n : pullback (𝟙 (Spec (CommRingCat.of A₀))) (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))) ⟶
      pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))) := g₀ false
  have hn : n ≫ pullback.snd f₁ _ = pullback.snd (𝟙 _) _ := hg₀ false
  have hcT : qZ ≫ m = gT ≫ qP := hcompat true qZ qP hqZ_fst hqZ_snd hqP_fst hqP_snd
  have hcS : qS ≫ n = gS ≫ qZ := hcompat false qS qZ hqS_fst hqS_snd hqZ_fst hqZ_snd
  refine ⟨T, hTfg, m, hm,
    inv (pullback.snd (𝟙 (Spec (CommRingCat.of A₀))) (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T)))) ≫ n, ?_,
    hg₁.isoPullback.hom ≫ qZ, hr, ?_, ?_⟩
  · rw [Category.assoc, IsIso.inv_comp_eq, Category.comp_id]
    exact hn
  ·
    rw [Category.assoc, ← Category.assoc qZ, hcT]
    simp only [gT, Category.assoc, hqP_fst, IsPullback.isoPullback_hom_fst, Iso.hom_inv_id_assoc]
  ·

    let uA : Spec (CommRingCat.of A) ⟶ pullback (𝟙 (Spec (CommRingCat.of A₀))) (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) :=
      pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) (𝟙 _) (by simp)
    have huA : uA ≫ gS = ε ≫ hg₁.isoPullback.hom := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_snd, Category.id_comp, Category.assoc,
          IsPullback.isoPullback_hom_fst]
      · rw [Category.assoc, hgS, pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd, hε]
    have huS : (uA ≫ qS) ≫ pullback.snd (𝟙 _) _ = Spec.map (CommRingCat.ofHom (algebraMap ↥T A)) := by
      rw [Category.assoc, hqS_snd, ← Category.assoc, pullback.lift_snd, Category.id_comp]
    rw [← Category.assoc, ← huA, Category.assoc, ← hcS, ← Category.assoc, ← huS]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]

end SmoothProperProjectiveModel

namespace SmoothProperProjectiveModel

theorem specMap_algebraMap_comp_tower (A₀ B A : Type u) [CommRing A₀] [CommRing B] [CommRing A] [Algebra A₀ B] [Algebra B A]
    [Algebra A₀ A] [IsScalarTower A₀ B A] :
    Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫ Spec.map (CommRingCat.ofHom (algebraMap A₀ B)) =
      Spec.map (CommRingCat.ofHom (algebraMap A₀ A)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

theorem stage_closed
    {A₀ : Type u} [CommRing A₀] {B : Type u} [CommRing B] [Algebra A₀ B] {A : Type u} [CommRing A] [Algebra B A] [Algebra A₀ A]
    [IsScalarTower A₀ B A] [Algebra.FiniteType A₀ B] (N : ℕ)
    {W : Scheme.{u}} (w : W ⟶ Spec (CommRingCat.of B)) [Smooth w] [IsProper w] [GeometricallyConnected w]
    (m : W ⟶ pullback (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B))))
    (hm : m ≫ pullback.snd _ _ = w)
    (σ : Spec (CommRingCat.of B) ⟶ W) (hσ : σ ≫ w = 𝟙 _)
    {Z : Scheme.{u}} {f : Z ⟶ Spec (CommRingCat.of A)} (r : Z ⟶ W)
    (hr : IsPullback r f w (Spec.map (CommRingCat.ofHom (algebraMap B A))))
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) [IsClosedImmersion ι] (hι : ι ≫ ProjSpace.π A N = f)
    (hcompat : ι ≫ ProjSpace.map A₀ A N = r ≫ m ≫ pullback.fst _ _)
    (ε : Spec (CommRingCat.of A) ⟶ Z) (hε : ε ≫ f = 𝟙 _) (hεσ : ε ≫ r = Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫ σ) :
    ∃ (T : Subalgebra A₀ A) (_ : T.FG) (Z₀ : Scheme.{u}) (f₀ : Z₀ ⟶ Spec (CommRingCat.of ↥T)) (g : Z ⟶ Z₀),
      IsPullback g f f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) ∧
      Smooth f₀ ∧ IsProper f₀ ∧ GeometricallyConnected f₀ ∧
      (∃ ι₀ : Z₀ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ↥T), IsClosedImmersion ι₀ ∧ ι₀ ≫ ProjSpace.π ↥T N = f₀) ∧
      ∃ ε₀ : Spec (CommRingCat.of ↥T) ⟶ Z₀, ε₀ ≫ f₀ = 𝟙 _ ∧ ε ≫ g = Spec.map (CommRingCat.ofHom (algebraMap ↥T A)) ≫ ε₀ := by
  classical
  have hmv : Smooth (m ≫ pullback.snd (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B)))) := by rw [hm]; infer_instance
  have hmv' : IsProper (m ≫ pullback.snd (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B)))) := by rw [hm]; infer_instance
  have hmv'' : GeometricallyConnected (m ≫ pullback.snd (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B)))) := by
    rw [hm]; infer_instance
  haveI : QuasiCompact m := QuasiCompact.of_comp m (pullback.snd (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B))))
  haveI : QuasiSeparated m := QuasiSeparated.of_comp m (pullback.snd (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B))))
  haveI : LocallyOfFiniteType m := locallyOfFiniteType_of_comp m (pullback.snd (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B))))
  have hP := ProjSpace.isPullback_map A₀ A N
  have hjB : Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫ Spec.map (CommRingCat.ofHom (algebraMap A₀ B)) =
      Spec.map (CommRingCat.ofHom (algebraMap A₀ A)) := specMap_algebraMap_comp_tower A₀ B A
  have hr' : IsPullback r f (m ≫ pullback.snd _ _) (Spec.map (CommRingCat.ofHom (algebraMap B A))) := by rw [hm]; exact hr

  have hA : ∀ mA : pullback (m ≫ pullback.snd (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B))))
        (Spec.map (CommRingCat.ofHom (algebraMap B A))) ⟶
        pullback (pullback.snd (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B))))
          (Spec.map (CommRingCat.ofHom (algebraMap B A))),
      mA ≫ pullback.fst _ _ = pullback.fst _ _ ≫ m → mA ≫ pullback.snd _ _ = pullback.snd _ _ → IsClosedImmersion mA := by
    intro mA h1 h2
    have big := (IsPullback.of_hasPullback (pullback.snd (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B))))
      (Spec.map (CommRingCat.ofHom (algebraMap B A)))).paste_horiz
      (IsPullback.of_hasPullback (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B))))
    rw [hjB] at big
    let eW := hr'.isoPullback
    let eV := hP.isoIsPullback _ _ big
    have heW_fst : eW.hom ≫ pullback.fst _ _ = r := hr'.isoPullback_hom_fst
    have heW_snd : eW.hom ≫ pullback.snd _ _ = f := hr'.isoPullback_hom_snd
    have heV_fst : eV.hom ≫ pullback.fst _ _ ≫ pullback.fst _ _ = ProjSpace.map A₀ A N := hP.isoIsPullback_hom_fst _ _ big
    have heV_snd : eV.hom ≫ pullback.snd _ _ = ProjSpace.π A N := hP.isoIsPullback_hom_snd _ _ big
    have key : eW.hom ≫ mA = ι ≫ eV.hom := by
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · simp only [Category.assoc]
          rw [reassoc_of% h1, reassoc_of% heW_fst, heV_fst, hcompat]
        · simp only [Category.assoc]
          rw [pullback.condition, reassoc_of% h2, reassoc_of% heW_snd, reassoc_of% heV_snd, reassoc_of% hι]
      · simp only [Category.assoc]
        rw [h2, heW_snd, heV_snd, hι]
    have : mA = eW.inv ≫ ι ≫ eV.hom := by rw [← key, Iso.inv_hom_id_assoc]
    rw [this]; infer_instance
  obtain ⟨T, hTfg, -, hmT⟩ :=
    AlgebraicGeometry.IsClosedImmersion.exists_fg_subalgebra_of_isClosedImmersion_pullback_map_of_quasiCompact (A₀ := B) (A := A)
      m (pullback.snd (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B)))) hA ∅

  let mT : pullback (m ≫ pullback.snd (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B))))
        (Spec.map (CommRingCat.ofHom (algebraMap B ↥T))) ⟶
      pullback (pullback.snd (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B))))
        (Spec.map (CommRingCat.ofHom (algebraMap B ↥T))) :=
    pullback.lift (pullback.fst _ _ ≫ m) (pullback.snd _ _) (by rw [Category.assoc]; exact pullback.condition)
  have hmTci : IsClosedImmersion mT := hmT mT (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have bigT := (IsPullback.of_hasPullback (pullback.snd (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B))))
      (Spec.map (CommRingCat.ofHom (algebraMap B ↥T)))).paste_horiz
      (IsPullback.of_hasPullback (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B))))
  rw [specMap_algebraMap_comp_tower A₀ B ↥T] at bigT
  let θ := bigT.isoIsPullback _ _ (ProjSpace.isPullback_map A₀ ↥T N)
  have hθ : θ.hom ≫ ProjSpace.π ↥T N = pullback.snd _ _ := bigT.isoIsPullback_hom_snd _ _ _

  obtain ⟨q, hq_fst, hq_snd⟩ := exists_transition T (m ≫ pullback.snd (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B))))
  have hg := isPullback_comp_transition T _ r hr' q hq_fst hq_snd
  have hε₀w : (Spec.map (CommRingCat.ofHom (algebraMap B ↥T)) ≫ σ) ≫
      (m ≫ pullback.snd (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B)))) =
      𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap B ↥T)) := by
    rw [hm, Category.assoc, hσ, Category.comp_id, Category.id_comp]
  have hfgT : (T.restrictScalars A₀).FG := by
    have i2 : Algebra.FiniteType B ↥T := (Subalgebra.fg_iff_finiteType _).1 hTfg
    have i3 : Algebra.FiniteType A₀ ↥T := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType A₀ B) i2
    exact (Subalgebra.fg_iff_finiteType (T.restrictScalars A₀)).2 i3
  have hs₀ : Smooth (pullback.snd (m ≫ pullback.snd (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B))))
      (Spec.map (CommRingCat.ofHom (algebraMap B ↥T)))) := inferInstance
  have hp₀ : IsProper (pullback.snd (m ≫ pullback.snd (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B))))
      (Spec.map (CommRingCat.ofHom (algebraMap B ↥T)))) := inferInstance
  have hc₀ : GeometricallyConnected (pullback.snd (m ≫ pullback.snd (ProjSpace.π A₀ N) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B))))
      (Spec.map (CommRingCat.ofHom (algebraMap B ↥T)))) := inferInstance
  have hι₀ci : IsClosedImmersion (mT ≫ θ.hom) := inferInstance
  have hι₀ : (mT ≫ θ.hom) ≫ ProjSpace.π ↥T N = pullback.snd _ _ := by rw [Category.assoc, hθ, pullback.lift_snd]
  have hε₀ : pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap B ↥T)) ≫ σ) (𝟙 _) hε₀w ≫ pullback.snd _ _ = 𝟙 _ :=
    pullback.lift_snd _ _ _
  have hεc : ε ≫ hr'.isoPullback.hom ≫ q =
      Spec.map (CommRingCat.ofHom (algebraMap ↥T A)) ≫ pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap B ↥T)) ≫ σ) (𝟙 _) hε₀w := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hq_fst, pullback.lift_fst]
      rw [hr'.isoPullback_hom_fst, hεσ, ← Category.assoc, specMap_algebraMap_comp_tower B ↥T A]
    · simp only [Category.assoc, hq_snd, pullback.lift_snd, Category.comp_id]
      rw [reassoc_of% hr'.isoPullback_hom_snd, reassoc_of% hε]
  exact ⟨T.restrictScalars A₀, hfgT, pullback (m ≫ pullback.snd _ _) (Spec.map (CommRingCat.ofHom (algebraMap B ↥T))), pullback.snd _ _,
    hr'.isoPullback.hom ≫ q, hg, hs₀, hp₀, hc₀, ⟨mT ≫ θ.hom, hι₀ci, hι₀⟩,
    pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap B ↥T)) ≫ σ) (𝟙 _) hε₀w, hε₀, hεc⟩

end SmoothProperProjectiveModel

open NeronModelInfra GoodReductionJacobian

theorem solution
    {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S))
    (hsm : Smooth f) (hpr : IsProper f)
    (hproj : ∃ (N : ℕ) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S)),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π S N = f)
    (hconn : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
      ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f)
    (S₁ : Subalgebra ℤ S) (hS₁ : S₁.FG) (Z₁ : Scheme.{u}) (f₁ : Z₁ ⟶ Spec (CommRingCat.of ↥S₁)) (g₁ : Z ⟶ Z₁)
    (hg₁ : IsPullback g₁ f f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥S₁ S))))
    (hsm₁ : Smooth f₁) (hpr₁ : IsProper f₁) (hgc₁ : GeometricallyConnected f₁) :
    ∃ (S₀ : Subalgebra ℤ S) (_ : S₀.FG) (Z₀ : Scheme.{u}) (f₀ : Z₀ ⟶ Spec (CommRingCat.of ↥S₀)) (g : Z ⟶ Z₀),
      IsPullback g f f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥S₀ S))) ∧
      Smooth f₀ ∧ IsProper f₀ ∧
      (∃ (N₀ : ℕ) (ι₀ : Z₀ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N₀ + 1)) ↥S₀)),
        IsClosedImmersion ι₀ ∧ ι₀ ≫ ProjSpace.π ↥S₀ N₀ = f₀) ∧
      (∀ (k : Type u) [Field k] [IsAlgClosed k] (x₀ : ↥S₀ →+* k),
        ConnectedSpace ↥(pullback f₀ (Spec.map (CommRingCat.ofHom x₀)))) ∧
      ∃ ε₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of ↥S₀))) f₀,
        ε.1 ≫ g = Spec.map (CommRingCat.ofHom (algebraMap ↥S₀ S)) ≫ ε₀.1 := by
  classical
  obtain ⟨N, ι, hιci, hιπ⟩ := hproj
  haveI := hsm₁
  haveI := hpr₁
  haveI := hgc₁
  haveI := hιci
  haveI : Algebra.FiniteType ℤ ↥S₁ := (Subalgebra.fg_iff_finiteType _).1 hS₁
  haveI : IsNoetherianRing ↥S₁ := Algebra.FiniteType.isNoetherianRing ℤ ↥S₁
  obtain ⟨T₁, hT₁fg, m, hm, σ, hσ, r, hr, hcompat, hεσ⟩ :=
    SmoothProperProjectiveModel.stage_frame (A₀ := ↥S₁) f₁ N g₁ hg₁ ι hιπ ε.1 ε.2
  haveI : IsScalarTower ↥S₁ ↥T₁ S := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  haveI : Algebra.FiniteType ↥S₁ ↥T₁ := (Subalgebra.fg_iff_finiteType _).1 hT₁fg
  obtain ⟨T₂, hT₂fg, Z₀, f₀, g, hg, hsm₀, hpr₀, hgc₀, ⟨ι₀, hι₀ci, hι₀π⟩, ε₀, hε₀, hεc⟩ :=
    SmoothProperProjectiveModel.stage_closed (A₀ := ↥S₁) (B := ↥T₁) (A := S) N
      (pullback.snd f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥S₁ ↥T₁)))) m hm σ hσ r hr ι hιπ hcompat ε.1 ε.2 hεσ
  have hfg : (T₂.restrictScalars ℤ).FG := by
    have i3 : Algebra.FiniteType ↥S₁ ↥T₂ := (Subalgebra.fg_iff_finiteType _).1 hT₂fg
    have i4 : Algebra.FiniteType ℤ ↥T₂ := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℤ ↥S₁) i3
    exact (Subalgebra.fg_iff_finiteType (T₂.restrictScalars ℤ)).2 i4
  have hgeo : geometrically (fun X => ConnectedSpace X) f₀ := by
    rw [← GeometricallyConnected.eq_geometrically]; exact hgc₀
  exact ⟨T₂.restrictScalars ℤ, hfg, Z₀, f₀, g, hg, hsm₀, hpr₀, ⟨N, ι₀, hι₀ci, hι₀π⟩,
    fun k _ _ x₀ => pullback_of_geometrically hgeo k (Spec.map (CommRingCat.ofHom x₀)), ⟨ε₀, hε₀⟩, hεc⟩
end
end S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_smooth_isProper_of_isClosedImmersion_proj_of_isPullback
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
theorem AlgebraicGeometry.exists_fg_subalgebra_isPullback_smooth_isProper_of_isClosedImmersion_proj_of_isPullback
    {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S))
    (hsm : Smooth f) (hpr : IsProper f)
    (hproj : ∃ (N : ℕ) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S)),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π S N = f)
    (hconn : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
      ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f)
    (S₁ : Subalgebra ℤ S) (hS₁ : S₁.FG) (Z₁ : Scheme.{u}) (f₁ : Z₁ ⟶ Spec (CommRingCat.of ↥S₁)) (g₁ : Z ⟶ Z₁)
    (hg₁ : IsPullback g₁ f f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥S₁ S))))
    (hsm₁ : Smooth f₁) (hpr₁ : IsProper f₁) (hgc₁ : GeometricallyConnected f₁) :
    ∃ (S₀ : Subalgebra ℤ S) (_ : S₀.FG) (Z₀ : Scheme.{u}) (f₀ : Z₀ ⟶ Spec (CommRingCat.of ↥S₀)) (g : Z ⟶ Z₀),
      IsPullback g f f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥S₀ S))) ∧
      Smooth f₀ ∧ IsProper f₀ ∧
      (∃ (N₀ : ℕ) (ι₀ : Z₀ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N₀ + 1)) ↥S₀)),
        IsClosedImmersion ι₀ ∧ ι₀ ≫ ProjSpace.π ↥S₀ N₀ = f₀) ∧
      (∀ (k : Type u) [Field k] [IsAlgClosed k] (x₀ : ↥S₀ →+* k),
        ConnectedSpace ↥(pullback f₀ (Spec.map (CommRingCat.ofHom x₀)))) ∧
      ∃ ε₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of ↥S₀))) f₀,
        ε.1 ≫ g = Spec.map (CommRingCat.ofHom (algebraMap ↥S₀ S)) ≫ ε₀.1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_smooth_isProper_of_isClosedImmersion_proj_of_isPullback.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_smooth_isProper_of_isClosedImmersion_proj
attribute [-instance] IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module
attribute [-instance] CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup
attribute [-instance] ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply
attribute [-simp] CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec
attribute [-simp] DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S))
    (hsm : Smooth f) (hpr : IsProper f)
    (hproj : ∃ (N : ℕ) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S)),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π S N = f)
    (hconn : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
      ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f) :
    ∃ (S₀ : Subalgebra ℤ S) (_ : S₀.FG) (Z₀ : Scheme.{u}) (f₀ : Z₀ ⟶ Spec (CommRingCat.of ↥S₀)) (g : Z ⟶ Z₀),
      IsPullback g f f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥S₀ S))) ∧
      Smooth f₀ ∧ IsProper f₀ ∧
      (∃ (N₀ : ℕ) (ι₀ : Z₀ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N₀ + 1)) ↥S₀)),
        IsClosedImmersion ι₀ ∧ ι₀ ≫ ProjSpace.π ↥S₀ N₀ = f₀) ∧
      (∀ (k : Type u) [Field k] [IsAlgClosed k] (x₀ : ↥S₀ →+* k),
        ConnectedSpace ↥(pullback f₀ (Spec.map (CommRingCat.ofHom x₀)))) ∧
      ∃ ε₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of ↥S₀))) f₀,
        ε.1 ≫ g = Spec.map (CommRingCat.ofHom (algebraMap ↥S₀ S)) ≫ ε₀.1 := by
  obtain ⟨S₁, hS₁, Z₁, f₁, g₁, hg₁, hsm₁, hpr₁, hgc₁⟩ :=
    AlgebraicGeometry.exists_fg_subalgebra_isPullback_smooth_isProper_geometricallyConnected f hsm hpr hconn
  exact AlgebraicGeometry.exists_fg_subalgebra_isPullback_smooth_isProper_of_isClosedImmersion_proj_of_isPullback f hsm hpr hproj hconn ε
    S₁ hS₁ Z₁ f₁ g₁ hg₁ hsm₁ hpr₁ hgc₁
end S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_smooth_isProper_of_isClosedImmersion_proj
end FermatProofs
end
section
attribute [-instance] IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module
attribute [-instance] CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup
attribute [-instance] ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply
attribute [-simp] CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec
attribute [-simp] DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.exists_fg_subalgebra_isPullback_smooth_isProper_of_isClosedImmersion_proj
    {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S))
    (hsm : Smooth f) (hpr : IsProper f)
    (hproj : ∃ (N : ℕ) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S)),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π S N = f)
    (hconn : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
      ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f) :
    ∃ (S₀ : Subalgebra ℤ S) (_ : S₀.FG) (Z₀ : Scheme.{u}) (f₀ : Z₀ ⟶ Spec (CommRingCat.of ↥S₀)) (g : Z ⟶ Z₀),
      IsPullback g f f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥S₀ S))) ∧
      Smooth f₀ ∧ IsProper f₀ ∧
      (∃ (N₀ : ℕ) (ι₀ : Z₀ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N₀ + 1)) ↥S₀)),
        IsClosedImmersion ι₀ ∧ ι₀ ≫ ProjSpace.π ↥S₀ N₀ = f₀) ∧
      (∀ (k : Type u) [Field k] [IsAlgClosed k] (x₀ : ↥S₀ →+* k),
        ConnectedSpace ↥(pullback f₀ (Spec.map (CommRingCat.ofHom x₀)))) ∧
      ∃ ε₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of ↥S₀))) f₀,
        ε.1 ≫ g = Spec.map (CommRingCat.ofHom (algebraMap ↥S₀ S)) ≫ ε₀.1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_smooth_isProper_of_isClosedImmersion_proj.solution
end
