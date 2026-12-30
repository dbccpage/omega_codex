import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.ProjPresentation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensorBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.MorphismGluing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.IsoOfFramesMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_nonempty_iso_of_toProj_eq

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite"

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace TwoPresSol

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {M : X.Modules} {N : ℕ}
  (𝔓 : Scheme.Modules.ProjPresentation M f N)

noncomputable abbrev D (R : Type u) [CommRing R] (N : ℕ) (i : Fin (N + 1)) :
    (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)).Opens :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i)

noncomputable abbrev U (i : Fin (N + 1)) : X.Opens := 𝔓.toProj ⁻¹ᵁ D R N i

noncomputable def r (i j : Fin (N + 1)) : Γ(X, U 𝔓 i) :=
  𝔓.toProj.app (D R N i) (Proj.awayToSection _ (MvPolynomial.X i) (ProjSpace.ratio R N i j))

noncomputable def a (i : Fin (N + 1)) (W : X.Opens) : Γ(M, W) :=
  M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (𝔓.σ i)

theorem map_a (i : Fin (N + 1)) {W W' : X.Opens} (h : W' ≤ W) :
    M.presheaf.map (homOfLE h).op (a 𝔓 i W) = a 𝔓 i W' := by
  unfold a
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  rfl

theorem bijective_smul_a (i : Fin (N + 1)) (W : X.Opens) (hW : W ≤ U 𝔓 i) :
    Function.Bijective fun g : Γ(X, W) => g • a 𝔓 i W :=
  𝔓.frame i W hW

theorem isFrameOn_a (i : Fin (N + 1)) (W : X.Opens) : Scheme.Modules.IsFrameOn (a 𝔓 i W) (U 𝔓 i) := by
  intro W' hW'W hW'U
  have hb := bijective_smul_a 𝔓 i W' hW'U
  have heq : (fun g : Γ(X, W') => g • M.presheaf.map (homOfLE hW'W).op (a 𝔓 i W)) = fun g => g • a 𝔓 i W' := by
    funext g; rw [map_a]
  rw [heq]; exact hb

noncomputable def uu (i j : Fin (N + 1)) (W : X.Opens) (hW : W ≤ U 𝔓 i) : Γ(X, W) :=
  X.presheaf.map (homOfLE hW).op (r 𝔓 i j)

theorem section_eq_transition_smul (i j : Fin (N + 1)) (W : X.Opens) (hW : W ≤ U 𝔓 i) :
    a 𝔓 j W = uu 𝔓 i j W hW • a 𝔓 i W := by
  have h0 := 𝔓.app_ratio_smul i j
  have h1 := congrArg (M.presheaf.map (homOfLE hW).op) h0
  rw [Scheme.Modules.map_smul] at h1
  change X.presheaf.map (homOfLE hW).op (r 𝔓 i j) • M.presheaf.map (homOfLE hW).op (a 𝔓 i (U 𝔓 i)) =
    M.presheaf.map (homOfLE hW).op (a 𝔓 j (U 𝔓 i)) at h1
  rw [map_a, map_a] at h1
  exact h1.symm

theorem uu_eq {M' : X.Modules} (𝔔 : Scheme.Modules.ProjPresentation M' f N) (h : 𝔓.toProj = 𝔔.toProj)
    (i j : Fin (N + 1)) (W : X.Opens) (hWP : W ≤ U 𝔓 i) (hWQ : W ≤ U 𝔔 i) :
    uu 𝔓 i j W hWP = uu 𝔔 i j W hWQ := by
  have key : ∀ (G G' : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (e : G = G')
      (hG : W ≤ G ⁻¹ᵁ D R N i) (hG' : W ≤ G' ⁻¹ᵁ D R N i),
      X.presheaf.map (homOfLE hG).op (G.app (D R N i) (Proj.awayToSection _ (MvPolynomial.X i) (ProjSpace.ratio R N i j))) =
      X.presheaf.map (homOfLE hG').op (G'.app (D R N i) (Proj.awayToSection _ (MvPolynomial.X i) (ProjSpace.ratio R N i j))) := by
    rintro G _ rfl _ _; rfl
  exact key _ _ h _ _

theorem iSup_U : ⨆ i, U 𝔓 i = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  let y := 𝔓.toProj.base x
  let j : Fin (N + 1) := (ProjSpace.affineOpenCover R N).openCover.idx y
  have hc : y ∈ Set.range ((ProjSpace.affineOpenCover R N).openCover.f j).base :=
    (ProjSpace.affineOpenCover R N).openCover.covers y
  have h2 : y ∈ (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      (MvPolynomial.X j) (ProjSpace.X_mem_one R N j) one_pos).opensRange :=
    Scheme.Hom.mem_opensRange.mpr hc
  rw [Proj.opensRange_awayι] at h2
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨j, h2⟩

noncomputable def coeff (i : Fin (N + 1)) (W : X.Opens) (hW : W ≤ U 𝔓 i) :
    Γ(M, W) →ₗ[Γ(X, W)] Γ(X, W) :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(X, W) _ (a 𝔓 i W)) (bijective_smul_a 𝔓 i W hW)).symm.toLinearMap

theorem coeff_smul (i : Fin (N + 1)) (W : X.Opens) (hW : W ≤ U 𝔓 i) (g : Γ(X, W)) :
    coeff 𝔓 i W hW (g • a 𝔓 i W) = g := by
  unfold coeff
  apply (bijective_smul_a 𝔓 i W hW).1
  change (LinearMap.toSpanSingleton Γ(X, W) _ (a 𝔓 i W))
    ((LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(X, W) _ (a 𝔓 i W)) (bijective_smul_a 𝔓 i W hW)).symm
      (g • a 𝔓 i W)) = g • a 𝔓 i W
  rw [← LinearEquiv.ofBijective_apply (hf := bijective_smul_a 𝔓 i W hW), LinearEquiv.apply_symm_apply]

variable {M' : X.Modules} (𝔔 : Scheme.Modules.ProjPresentation M' f N) (h : 𝔓.toProj = 𝔔.toProj)

include h in
theorem U_eq (i : Fin (N + 1)) : U 𝔓 i = U 𝔔 i := by
  change 𝔓.toProj ⁻¹ᵁ D R N i = 𝔔.toProj ⁻¹ᵁ D R N i
  rw [h]

noncomputable def floc (W : X.Opens) (hW : ∃ i, W ≤ U 𝔓 i) : Γ(M, W) →ₗ[Γ(X, W)] Γ(M', W) :=
  (LinearMap.toSpanSingleton Γ(X, W) _ (a 𝔔 hW.choose W)).comp (coeff 𝔓 hW.choose W hW.choose_spec)

include h in

theorem localHom_smul_a (W : X.Opens) (hW : ∃ i, W ≤ U 𝔓 i) (j : Fin (N + 1)) (hj : W ≤ U 𝔓 j) (g : Γ(X, W)) :
    floc 𝔓 𝔔 W hW (g • a 𝔓 j W) = g • a 𝔔 j W := by
  set i := hW.choose with hi
  have hiW : W ≤ U 𝔓 i := hW.choose_spec
  have hiWQ : W ≤ U 𝔔 i := (U_eq 𝔓 𝔔 h i) ▸ hiW
  unfold floc
  rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply]
  rw [section_eq_transition_smul 𝔓 i j W hiW, smul_smul, coeff_smul 𝔓, section_eq_transition_smul 𝔔 i j W hiWQ, smul_smul,
    uu_eq 𝔓 𝔔 h i j W hiW hiWQ]

include h in
theorem localMap_apply_section (W : X.Opens) (hW : ∃ i, W ≤ U 𝔓 i) (j : Fin (N + 1)) (hj : W ≤ U 𝔓 j) :
    floc 𝔓 𝔔 W hW (a 𝔓 j W) = a 𝔔 j W := by
  have := localHom_smul_a 𝔓 𝔔 h W hW j hj 1
  rwa [one_smul, one_smul] at this

include h in

theorem map_localHom (W W' : X.Opens) (hW : ∃ i, W ≤ U 𝔓 i) (hle : W' ≤ W) (x : Γ(M, W)) :
    M'.presheaf.map (homOfLE hle).op (floc 𝔓 𝔔 W hW x) =
      floc 𝔓 𝔔 W' (hW.imp fun _ hi => hle.trans hi) (M.presheaf.map (homOfLE hle).op x) := by
  obtain ⟨i, hi⟩ := hW
  obtain ⟨g, rfl⟩ := (bijective_smul_a 𝔓 i W hi).2 x
  simp only []
  rw [localHom_smul_a 𝔓 𝔔 h W ⟨i, hi⟩ i hi g, Scheme.Modules.map_smul, Scheme.Modules.map_smul, map_a 𝔓, map_a 𝔔,
    localHom_smul_a 𝔓 𝔔 h W' _ i (hle.trans hi)]

end TwoPresSol

open TwoPresSol in
theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} {M M' : X.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation f N) (𝔔 : M'.ProjPresentation f N) (h : 𝔓.toProj = 𝔔.toProj) :
    Nonempty (M ≅ M') := by
  obtain ⟨F, hF, -⟩ := AlgebraicGeometry.Scheme.Modules.existsUnique_hom_app_eq_of_iSup_eq_top
    M M' (U 𝔓) (iSup_U 𝔓)
    (fun W hW => floc 𝔓 𝔔 W hW) (fun W W' hW hle x => map_localHom 𝔓 𝔔 h W W' hW hle x)
  haveI : IsIso F :=
    AlgebraicGeometry.Scheme.Modules.isIso_of_isFrameOn_of_iSup_eq_top_monoidalV2 F (U 𝔓) (iSup_U 𝔓)
      (fun i => a 𝔓 i (U 𝔓 i)) (fun i => a 𝔔 i (U 𝔓 i))
      (fun i => isFrameOn_a 𝔓 i _) (fun i => (isFrameOn_a 𝔔 i (U 𝔓 i)).mono (U_eq 𝔓 𝔔 h i).le)
      (fun i => by rw [hF (U 𝔓 i) ⟨i, le_rfl⟩]; exact localMap_apply_section 𝔓 𝔔 h _ ⟨i, le_rfl⟩ i le_rfl)
  exact ⟨asIso F⟩
end S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_nonempty_iso_of_toProj_eq
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory
attribute [-simp] PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.Scheme.Modules.ProjPresentation.nonempty_iso_of_toProj_eq
    {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} {M M' : X.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation f N) (𝔔 : M'.ProjPresentation f N) (h : 𝔓.toProj = 𝔔.toProj) :
    Nonempty (M ≅ M') := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_nonempty_iso_of_toProj_eq.solution
end
