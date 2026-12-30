import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.ProjPresentation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.GluingOfCocycle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.TwistingSheaf
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.Trivialisation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_projPresentation_toProj_eq_and_locallyTrivial

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_projPresentation_toProj_eq_and_locallyTrivial.AlgebraicGeometry MvPolynomial HomogeneousLocalization"

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.pullback Scheme Proj Proj.basicOpen Scheme.Modules Proj.iSup_basicOpen_eq_top ProjSpace.π ProjSpace.irrelevant_le_span_X Scheme.Modules.glueOfCocycle Scheme.Modules.isFrameOn_glueFrame Scheme.Modules.IsFrameOn ProjSpace.pullbackChart ProjSpace.frameUnit ProjSpace.restrictFun ProjSpace.restrictFun_restrictFun ProjSpace.pullbackOverlap ProjSpace.pullbackOverlap_eq_inf ProjSpace.frameUnit_cocycle ProjSpace.frameUnit_self Scheme.Modules.IsFrameOn.nonempty_pullback_iso_unit"
namespace ProjSpace
p2m_export "AlgebraicGeometry.ProjSpace" "π irrelevant_le_span_X ratio map pullbackChart frameUnit restrictFun restrictFun_restrictFun pullbackOverlap pullbackOverlap_eq_inf frameUnit_cocycle frameUnit_self"
namespace PRES
p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry"

open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.GlueOfCocycle

variable {A : Type u} [CommRing A] {n : ℕ} {X : Scheme.{u}}
  (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A

def U (i : ULift.{u} (Fin (n + 1))) : X.Opens := ProjSpace.pullbackChart φ i.down

def fu (i j : ULift.{u} (Fin (n + 1))) : Γ(X, U φ i) := ProjSpace.frameUnit φ i.down j.down

theorem transitionUnit_self (i : ULift.{u} (Fin (n + 1))) : fu φ i i = 1 := ProjSpace.frameUnit_self φ i.down

theorem transitionUnit_cocycle (i j k : ULift.{u} (Fin (n + 1))) {W : X.Opens} (hi : W ≤ U φ i) (hj : W ≤ U φ j) :
    rO hi (fu φ i j) * rO hj (fu φ j k) = rO hi (fu φ i k) := by
  have hW : W ≤ ProjSpace.pullbackOverlap φ i.down j.down := by
    rw [ProjSpace.pullbackOverlap_eq_inf]; exact le_inf hi hj
  have key := congrArg (ProjSpace.restrictFun hW) (ProjSpace.frameUnit_cocycle φ i.down j.down k.down)
  rw [map_mul, ProjSpace.restrictFun_restrictFun, ProjSpace.restrictFun_restrictFun,
    ProjSpace.restrictFun_restrictFun] at key
  exact key

def cocycle : UnitCocycle (U φ) where
  u i j := rO inf_le_left (fu φ i j)
  refl i := by rw [transitionUnit_self, map_one]
  cocycle i j k := by
    rw [restrictionMap_restrictionMap, restrictionMap_restrictionMap, restrictionMap_restrictionMap]
    exact transitionUnit_cocycle φ i j k _ _

def σ (i : ULift.{u} (Fin (n + 1))) : Γ(glueOfCocycle (cocycle φ), ⊤) :=
  glueMk (cocycle φ) ⊤ (fun k => rO inf_le_right (fu φ k i)) fun k l => by
    show rO _ (rO _ (fu φ k i)) = rO _ (rO _ (fu φ k l)) * rO _ (rO _ (fu φ l i))
    rw [restrictionMap_restrictionMap, restrictionMap_restrictionMap, restrictionMap_restrictionMap]
    exact (transitionUnit_cocycle φ k l i _ _).symm

theorem map_σ (i : ULift.{u} (Fin (n + 1))) :
    (glueOfCocycle (cocycle φ)).presheaf.map (homOfLE (le_top : U φ i ≤ ⊤)).op (σ φ i) = glueFrame (cocycle φ) i := by
  apply glue_ext
  intro k
  rw [glueComponent_map, glueComponent_glueFrame]
  show rO _ (rO _ (fu φ k i)) = rO _ (rO _ (fu φ k i))
  rw [restrictionMap_restrictionMap, restrictionMap_restrictionMap]

theorem map_σ_of_le (i : ULift.{u} (Fin (n + 1))) {V : X.Opens} (hV : V ≤ U φ i) :
    (glueOfCocycle (cocycle φ)).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (σ φ i) =
      (glueOfCocycle (cocycle φ)).presheaf.map (homOfLE hV).op (glueFrame (cocycle φ) i) := by
  rw [← map_σ φ i, ← CategoryTheory.comp_apply, ← (glueOfCocycle (cocycle φ)).presheaf.map_comp]
  rfl

theorem transitionUnit_smul_map_section (i j : ULift.{u} (Fin (n + 1))) :
    fu φ i j • (glueOfCocycle (cocycle φ)).presheaf.map (homOfLE (le_top : U φ i ≤ ⊤)).op (σ φ i) =
      (glueOfCocycle (cocycle φ)).presheaf.map (homOfLE (le_top : U φ i ≤ ⊤)).op (σ φ j) := by
  rw [map_σ]
  apply glue_ext
  intro k
  rw [glueComponent_smul, glueComponent_glueFrame, glueComponent_map]
  show rO _ (fu φ i j) * rO _ (rO _ (fu φ k i)) = rO _ (rO _ (fu φ k j))
  rw [restrictionMap_restrictionMap, restrictionMap_restrictionMap, mul_comm]
  exact transitionUnit_cocycle φ k i j _ _

theorem exists_mem_U (x : X) : ∃ i, x ∈ U φ i := by
  have h := Proj.iSup_basicOpen_eq_top 𝒜 (fun j : Fin (n + 1) => MvPolynomial.X j) (ProjSpace.irrelevant_le_span_X A n)
  have hx : φ.base x ∈ (⨆ j : Fin (n + 1), Proj.basicOpen 𝒜 (MvPolynomial.X j)) := by rw [h]; trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  exact ⟨⟨j⟩, hj⟩

def pres : (glueOfCocycle (cocycle φ)).ProjPresentation (φ ≫ ProjSpace.π A n) n where
  σ i := σ φ ⟨i⟩
  toProj := φ
  toProj_π := rfl
  frame i V hV := by
    rw [map_σ_of_le φ ⟨i⟩ hV]
    exact isFrameOn_glueFrame (cocycle φ) ⟨i⟩ hV hV
  app_ratio_smul i j := transitionUnit_smul_map_section φ ⟨i⟩ ⟨j⟩

end AlgebraicGeometry.ProjSpace.PRES

end

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_projPresentation_toProj_eq_and_locallyTrivial.AlgebraicGeometry MvPolynomial"
attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {A : Type u} [CommRing A] {n : ℕ} {X : Scheme.{u}}
    (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) :
    ∃ (L : X.Modules) (𝔓 : L.ProjPresentation (φ ≫ ProjSpace.π A n) n), 𝔓.toProj = φ ∧
      ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
        Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) := by
  refine ⟨AlgebraicGeometry.Scheme.Modules.glueOfCocycle (AlgebraicGeometry.ProjSpace.PRES.cocycle φ),
    AlgebraicGeometry.ProjSpace.PRES.pres φ, rfl, fun x => ?_⟩
  obtain ⟨i, hi⟩ := AlgebraicGeometry.ProjSpace.PRES.exists_mem_U φ x
  exact ⟨AlgebraicGeometry.ProjSpace.PRES.U φ i, hi,
    AlgebraicGeometry.Scheme.Modules.IsFrameOn.nonempty_pullback_iso_unit
      (AlgebraicGeometry.Scheme.Modules.isFrameOn_glueFrame (AlgebraicGeometry.ProjSpace.PRES.cocycle φ) i)
      (AlgebraicGeometry.ProjSpace.PRES.U φ i) le_rfl le_rfl⟩
end S_AlgebraicGeometry_ProjSpace_exists_projPresentation_toProj_eq_and_locallyTrivial
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra
attribute [-instance] TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits open AlgebraicGeometry hiding OModulePresheaf open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.exists_projPresentation_toProj_eq_and_locallyTrivial
    {A : Type u} [CommRing A] {n : ℕ} {X : Scheme.{u}}
    (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) :
    ∃ (L : X.Modules) (𝔓 : L.ProjPresentation (φ ≫ ProjSpace.π A n) n), 𝔓.toProj = φ ∧
      ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
        Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_projPresentation_toProj_eq_and_locallyTrivial.solution
end
