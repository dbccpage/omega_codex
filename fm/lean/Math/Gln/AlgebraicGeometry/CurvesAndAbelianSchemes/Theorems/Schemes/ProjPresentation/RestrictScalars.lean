import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.ProjPresentation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.TwistingSheaf
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChangePreimageBasicOpen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.AwaySectionRestriction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_sigma_eq_toProj_eq_comp_map_of_algebraMap

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

attribute [local instance] MvPolynomial.gradedAlgebra

namespace CompBaseSol

theorem smul_map_eq_of_eq {X : Scheme.{u}} (M : X.Modules) {W W' : X.Opens} (ρ : W ⟶ W') (e : W' = W)
    (s t : Γ(M, ⊤)) (g' : Γ(X, W'))
    (h : (X.presheaf.map ρ.op g') • M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s =
      M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op t) :
    g' • M.presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op s = M.presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op t := by
  subst e
  have hρ : ρ = 𝟙 _ := Subsingleton.elim _ _
  rw [hρ, op_id, CategoryTheory.Functor.map_id] at h
  exact h

end CompBaseSol

theorem solution
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
    {M : X.Modules} {N : ℕ} (𝔓 : M.ProjPresentation f N) :
    ∃ 𝔓' : M.ProjPresentation (f ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))) N,
      (∀ i, 𝔓'.σ i = 𝔓.σ i) ∧ 𝔓'.toProj = 𝔓.toProj ≫ ProjSpace.map R A N := by

  have hpre : ∀ i : Fin (N + 1),
      (𝔓.toProj ≫ ProjSpace.map R A N) ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i) =
        𝔓.toProj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A) (MvPolynomial.X i) := by
    intro i
    rw [← ProjSpace.map_preimage_basicOpen_X R A N i]
    rfl
  refine ⟨{ σ := 𝔓.σ
            toProj := 𝔓.toProj ≫ ProjSpace.map R A N
            toProj_π := ?_
            frame := ?_
            app_ratio_smul := ?_ }, fun i => rfl, rfl⟩
  · rw [Category.assoc, (ProjSpace.isPullback_map R A N).w, ← Category.assoc, 𝔓.toProj_π]
  · intro i V hV
    rw [hpre i] at hV
    exact 𝔓.frame i V hV
  · intro i j

    have hle : Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A) (MvPolynomial.X i) ≤
        ProjSpace.map R A N ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i) :=
      (ProjSpace.map_preimage_basicOpen_X R A N i).symm.le
    have key := AlgebraicGeometry.ProjSpace.restrictFun_app_app_awayToSection_eq_app_awayToSection_map
      (𝟙 _) A (𝟙 _) (ProjSpace.map R A N) (by simp) 1 (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X R j) i
      (by simpa using hle)
    refine CompBaseSol.smul_map_eq_of_eq M ((Opens.map 𝔓.toProj.base).map (homOfLE hle)) (hpre i) (𝔓.σ i) (𝔓.σ j) _ ?_

    convert 𝔓.app_ratio_smul i j using 2
    rw [Scheme.Hom.comp_app]
    have nat0 := Scheme.Hom.naturality 𝔓.toProj (homOfLE hle).op
    have e1 : (Scheme.Hom.app (ProjSpace.map R A N) (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i)) ≫
        Scheme.Hom.app 𝔓.toProj (ProjSpace.map R A N ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i))) ≫
          X.presheaf.map ((Opens.map 𝔓.toProj.base).map (homOfLE hle).op.unop).op =
        Scheme.Hom.app (ProjSpace.map R A N) (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i)) ≫
          ((Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)).presheaf.map (homOfLE hle).op ≫
            Scheme.Hom.app 𝔓.toProj (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A) (MvPolynomial.X i))) := by
      rw [Category.assoc, ← nat0]
    have key' : ((Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)).presheaf.map (homOfLE hle).op)
        ((ProjSpace.map R A N).app _ (Proj.awayToSection _ (MvPolynomial.X i) (ProjSpace.ratio R N i j))) =
        Proj.awayToSection _ (MvPolynomial.X i) (ProjSpace.ratio A N i j) := by
      have k := key
      erw [Scheme.Hom.id_app, Scheme.Hom.id_app] at k
      convert k using 3
      all_goals first
        | rfl
        | (erw [CategoryTheory.id_apply]
           congr 1
           apply HomogeneousLocalization.val_injective
           simp [ProjSpace.ratio, HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_mk, MvPolynomial.map_X])
    rw [← key']
    exact CategoryTheory.ConcreteCategory.congr_hom e1 (Proj.awayToSection _ (MvPolynomial.X i) (ProjSpace.ratio R N i j))
end S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_sigma_eq_toProj_eq_comp_map_of_algebraMap
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free ProjSpaceCech.GradedModule.H.module
attribute [-instance] ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_sigma_eq_toProj_eq_comp_map_of_algebraMap
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
    {M : X.Modules} {N : ℕ} (𝔓 : M.ProjPresentation f N) :
    ∃ 𝔓' : M.ProjPresentation (f ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))) N,
      (∀ i, 𝔓'.σ i = 𝔓.σ i) ∧ 𝔓'.toProj = 𝔓.toProj ≫ ProjSpace.map R A N := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_sigma_eq_toProj_eq_comp_map_of_algebraMap.solution
end
