import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.AdaptedFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChangeComposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.CompLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section

namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_comp

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem solution
    {g N n : ℕ} {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S') (ψ : S' →+* S'')
    (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S')
    (X'' : FramedPolarisedAbelianScheme g N n S'')
    (h : FramedPolarisedAbelianScheme.IsPullback φ X X') (h' : FramedPolarisedAbelianScheme.IsPullback ψ X' X'') :
    FramedPolarisedAbelianScheme.IsPullback (ψ.comp φ) X X'' := by
  classical
  letI a1 : Algebra S S' := φ.toAlgebra
  letI a2 : Algebra S' S'' := ψ.toAlgebra
  letI a3 : Algebra S S'' := (ψ.comp φ).toAlgebra
  haveI : IsScalarTower S S' S'' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨gA', hg', hhom', hP', ⟨pol'⟩, hι'⟩ := h
  obtain ⟨gA'', hg'', hhom'', hP'', ⟨pol''⟩, hι''⟩ := h'
  have hSpec : Spec.map (CommRingCat.ofHom (ψ.comp φ)) =
      Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  have hg : CategoryTheory.IsPullback (gA'' ≫ gA') X''.f X.f (Spec.map (CommRingCat.ofHom (ψ.comp φ))) := by
    rw [hSpec]
    exact hg''.paste_horiz hg'
  refine ⟨gA'' ≫ gA', hg, ?_, ?_, ⟨?_⟩, ?_⟩
  ·
    intro T₀ t'' x y
    rw [← Category.assoc, hhom'' t'' x y, hhom' _ _ _]

    have hψ1 : 𝟙 T₀ ≫ ((t'' ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ Spec.map (CommRingCat.ofHom φ)) =
        t'' ≫ Spec.map (CommRingCat.ofHom (ψ.comp φ)) := by
      rw [Category.id_comp, hSpec, Category.assoc]
    have key := fun (a b : SchemeHomOver ((t'' ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ Spec.map (CommRingCat.ofHom φ)) X.f) =>
      congrArg Subtype.val (X.L.mul_natural _ _ (𝟙 T₀) hψ1 a b)
    simp only [GoodReductionJacobian.schemeHomOverComp_coe, Category.id_comp] at key
    rw [key]
    congr 2 <;> exact Subtype.ext (by simp [GoodReductionJacobian.schemeHomOverComp_coe])
  ·
    intro i
    rw [← Category.assoc, hP'' i, Category.assoc, hP' i, ← Category.assoc, ← hSpec]
  ·
    exact ((Scheme.Modules.pullbackComp gA'' gA').app X.pol).symm ≪≫ (Scheme.Modules.pullback gA'').mapIso pol' ≪≫ pol''
  ·
    have hpb1 : CategoryTheory.IsPullback gA' (X'.frame.toProj ≫ ProjSpace.π S' N) (X.frame.toProj ≫ ProjSpace.π S N)
        (Spec.map (CommRingCat.ofHom (algebraMap S S'))) := by
      rw [X'.frame.toProj_π, X.frame.toProj_π]; exact hg'
    have hpb2 : CategoryTheory.IsPullback gA'' (X''.frame.toProj ≫ ProjSpace.π S'' N) (X'.frame.toProj ≫ ProjSpace.π S' N)
        (Spec.map (CommRingCat.ofHom (algebraMap S' S''))) := by
      rw [X''.frame.toProj_π, X'.frame.toProj_π]; exact hg''
    exact ((AlgebraicGeometry.ProjSpace.isPullback_comp_and_comp_eq_map_of_isScalarTower S' S'' X.frame.toProj
      X'.frame.toProj X''.frame.toProj gA' gA'' hpb1 hι'.symm hpb2 hι''.symm).2).symm
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_comp
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup ProjSpaceCech.GradedModule.H.module
attribute [-instance] ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.HilbertFunctor.Point.mk.injEq AlgebraicGeometry.HilbertFunctor.Point.mk.sizeOf_spec

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.isPullback_comp
    {g N n : ℕ} {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S') (ψ : S' →+* S'')
    (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S')
    (X'' : FramedPolarisedAbelianScheme g N n S'')
    (h : FramedPolarisedAbelianScheme.IsPullback φ X X') (h' : FramedPolarisedAbelianScheme.IsPullback ψ X' X'') :
    FramedPolarisedAbelianScheme.IsPullback (ψ.comp φ) X X'' := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_comp.solution
end
