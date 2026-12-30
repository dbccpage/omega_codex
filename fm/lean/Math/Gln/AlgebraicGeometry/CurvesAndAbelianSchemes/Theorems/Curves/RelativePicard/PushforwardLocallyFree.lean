import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicGeometry.TwoChartCechSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.LocallyFreeOfRank
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiCoherent.TildePushforwardLocallyTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyFree.Tilde
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.TwoChartCech.MumfordProjectiveKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyFree.ProjectiveSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.SectionsFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.GlobalSectionsH0
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyFree.OfIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.AffineSectionsBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.AlgebraicallyTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.SmoothProperCurveFiniteMap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.ThetaBundle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothProperCurve.FiniteMapBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothProperCurve.CohomologyFinite
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PushforwardRestrict
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyFree.LocalCriterion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyFree.Pullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.PullbackBaseChangeIsomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.AffineOpenPullbackSquare
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.SectionsFiniteGeneration
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.CohomologyOfIso
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isLocallyFreeOfRank_pushforward_of_twoAffineOpenCover
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isLocallyFreeOfRank_pushforward_of_twoAffineOpenCover.AlgebraicGeometry Opposite TopologicalSpace TensorProduct"

namespace TwoChartCech
p2m_export "TwoChartCech" "Sections Sections.cechDiff_apply Mumford.projective_ker_of_fibre_surjective"
p2m_open "TwoChartCech"

theorem surjective_baseChange_and_finrank_ker_of_comm
    {A : Type u} [CommRing A] {K : Type u} [Field K] [Algebra A K]
    {C0 C1 : Type u} [AddCommGroup C0] [Module A C0] [AddCommGroup C1] [Module A C1]
    {C0' C1' : Type u} [AddCommGroup C0'] [Module K C0'] [AddCommGroup C1'] [Module K C1']
    (d : C0 →ₗ[A] C1) (d' : C0' →ₗ[K] C1')
    (e0 : K ⊗[A] C0 ≃ₗ[K] C0') (e1 : K ⊗[A] C1 ≃ₗ[K] C1')
    (h : d' ∘ₗ e0.toLinearMap = e1.toLinearMap ∘ₗ d.baseChange K) :
    (Function.Surjective d' → Function.Surjective (d.baseChange K)) ∧
      Module.finrank K (LinearMap.ker (d.baseChange K)) = Module.finrank K (LinearMap.ker d') := by
  have hd : d.baseChange K = e1.symm.toLinearMap ∘ₗ d' ∘ₗ e0.toLinearMap := by
    rw [h]
    ext x
    simp
  refine ⟨fun hs => ?_, ?_⟩
  · rw [hd]
    exact e1.symm.surjective.comp (hs.comp e0.surjective)
  · have hk : LinearMap.ker (d.baseChange K) = (LinearMap.ker d').comap e0.toLinearMap := by
      rw [hd]
      ext x
      simp [LinearMap.mem_ker]
    rw [hk, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

end TwoChartCech

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Surjective Scheme.Modules.pushforward Scheme.Modules.pullback Scheme.Hom Spec Scheme.Modules.mapPresheaf_app Scheme Scheme.Modules.fromTildeΓ Flat modulesSpecToSheaf Scheme.Modules.pullbackPushforwardAdjunction IsAffineOpen Scheme.Modules tilde Scheme.ΓSpecIso Scheme.Hom.appLE_eq_app Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.specMap Scheme.Modules.IsLocallyFreeOfRank"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "ringCatSheaf Modules.pushforward Modules.pullback Hom Γ Modules.mapPresheaf_app Modules.fromTildeΓ Modules.pullbackPushforwardAdjunction Modules Opens ΓSpecIso Hom.appLE_eq_app TwoAffineOpenCover TwoAffineOpenCover.specMap Modules.IsLocallyFreeOfRank"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "pushforward pullback presheaf Hom mapPresheaf_app fromTildeΓ pullbackPushforwardAdjunction map_smul IsLocallyFreeOfRank isIso_fromTildeGamma_pushforward_of_locallyTrivial isLocallyFreeOfRank_tilde projective_sections_of_locallyTrivial IsLocallyFreeOfRank.of_iso exists_linearEquiv_sections_baseChange_of_locallyTrivial"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover"

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (π : X ⟶ Spec (.of A))

namespace Hom p2m_export "AlgebraicGeometry.Scheme.Modules.Hom" "mapPresheaf app" end Hom
p2m_open_scoped "AlgebraicGeometry.Scheme.Modules.Hom" in
omit π in

lemma Hom.app_presheaf_map {F G : X.Modules} (η : F ⟶ G) {U V : X.Opens} (i : V ⟶ U) (s : Γ(F, U)) :
    (η.app V).hom (F.presheaf.map i.op s) = G.presheaf.map i.op ((η.app U).hom s) := by
  have h := η.mapPresheaf.naturality i.op
  simp only [Scheme.Modules.mapPresheaf_app] at h
  simpa [CategoryTheory.comp_apply] using ConcreteCategory.congr_hom h s

noncomputable abbrev globalSectionsModule (F : X.Modules) : ModuleCat A :=
  ((modulesSpecToSheaf (R := .of A)).obj ((Scheme.Modules.pushforward π).obj F)).presheaf.obj (op ⊤)

noncomputable def globalSectionsEquiv (F : X.Modules) :
    letI := moduleSectionsOfHom π F ⊤
    globalSectionsModule π F ≃ₗ[A] Γ(F, ⊤) :=
  letI := moduleSectionsOfHom π F ⊤
  { toFun := fun s => (show Γ(F, ⊤) from s)
    invFun := fun s => (show globalSectionsModule π F from s)
    map_add' := fun _ _ => rfl
    map_smul' := fun a s => by
      show (show Γ(X, ⊤) from ((π.app ⊤).hom ((((Spec (CommRingCat.of A)).presheaf.map
          (homOfLE (le_top (a := ⊤))).op).hom) ((Scheme.ΓSpecIso (.of A)).inv.hom a)))) • (show Γ(F, ⊤) from s) =
        ((π.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of A)).inv.hom a)) • (show Γ(F, ⊤) from s)
      congr 1
      have h1 : (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ ⊤)) = 𝟙 _ :=
        Subsingleton.elim _ _
      have e1 : (Spec (CommRingCat.of A)).presheaf.map (homOfLE (le_top (a := (⊤ : (Spec (CommRingCat.of A)).Opens)))).op = 𝟙 _ := by
        rw [h1, op_id, CategoryTheory.Functor.map_id]
      have e2 : π.appLE ⊤ ⊤ le_top = π.app ⊤ := Scheme.Hom.appLE_eq_app _
      rw [e2, e1]
      rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

omit π in

private theorem _root_.Module.Flat.prod_of_flat {R : Type u} [CommRing R] (M N : Type u) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Flat R M] [Module.Flat R N] : Module.Flat R (M × N) := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro P Q _ _ _ _ f hf
  have h1 := Module.Flat.rTensor_preserves_injective_linearMap (M := M) f hf
  have h2 := Module.Flat.rTensor_preserves_injective_linearMap (M := N) f hf
  have hsq : ∀ x, TensorProduct.prodRight R R Q M N (f.rTensor (M × N) x) =
      ((f.rTensor M).prodMap (f.rTensor N)) (TensorProduct.prodRight R R P M N x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul p mn => simp [LinearMap.rTensor_tmul, LinearMap.prodMap_apply, TensorProduct.prodRight_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  intro x y hxy
  have h := congrArg (TensorProduct.prodRight R R Q M N) hxy
  rw [hsq, hsq] at h
  have hinj : Function.Injective ((f.rTensor M).prodMap (f.rTensor N)) := h1.prodMap h2
  exact (TensorProduct.prodRight R R P M N).injective (hinj h)

p2m_alias "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isLocallyFreeOfRank_pushforward_of_twoAffineOpenCover.Module.Flat.prod_of_flat" "Module.Flat.prod_of_flat"

theorem isLocallyFreeOfRank_pushforward_of_twoAffineOpenCover_aux
    [IsNoetherianRing A] [Flat π] (𝒱 : X.TwoAffineOpenCover) (F : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj F ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (hfin : Module.Finite A (𝒱.sectionsOf π F).H0 ∧ Module.Finite A (𝒱.sectionsOf π F).H1) (n : ℕ)
    (exists_place_above₆ : ∀ (K : Type u) [Field K] [Algebra A K],
      Subsingleton ((𝒱.pullback π K).sectionsOf (pullback.snd π (specMap A K))
        ((Scheme.Modules.pullback (pullback.fst π (specMap A K))).obj F)).H1 ∧
      Module.finrank K ((𝒱.pullback π K).sectionsOf (pullback.snd π (specMap A K))
        ((Scheme.Modules.pullback (pullback.fst π (specMap A K))).obj F)).H0 = n) :
    Scheme.Modules.IsLocallyFreeOfRank n ((Scheme.Modules.pushforward π).obj F) := by
  classical
  set S := 𝒱.sectionsOf π F with hS

  have flat_sections : ∀ (U : X.Opens), IsAffineOpen U →
      letI := moduleSectionsOfHom π F U; Module.Flat A Γ(F, U) := by
    intro U hU
    letI := algebraOfHom π U
    letI := moduleSectionsOfHom π F U
    haveI : IsScalarTower A Γ(X, U) Γ(F, U) := isScalarTower_sections π F U
    haveI : Module.Flat A Γ(X, U) := flat_sections_of_flat π U hU
    haveI : Module.Projective Γ(X, U) Γ(F, U) := projective_sections_of_locallyTrivial F htriv ⟨U, hU⟩
    exact Module.Flat.trans A Γ(X, U) Γ(F, U)
  haveI : Module.Flat A S.M0 := flat_sections 𝒱.U0 𝒱.isAffineOpen_U0
  haveI : Module.Flat A S.M1 := flat_sections 𝒱.U1 𝒱.isAffineOpen_U1
  haveI : Module.Flat A S.M01 := flat_sections (𝒱.U0 ⊓ 𝒱.U1) 𝒱.isAffineOpen_inf
  haveI : Module.Flat A (S.M0 × S.M1) := Module.Flat.prod_of_flat S.M0 S.M1
  haveI : Module.Finite A (LinearMap.ker S.cechDiff) := hfin.1
  haveI : Module.Finite A (S.M01 ⧸ LinearMap.range S.cechDiff) := hfin.2

  have hsq : ∀ (K : Type u) [Field K] [Algebra A K],
      Function.Surjective (S.cechDiff.baseChange K) ∧
        Module.finrank K (LinearMap.ker (S.cechDiff.baseChange K)) = n := by
    intro K _ _
    obtain ⟨hH1, hH0⟩ := exists_place_above₆ K

    set fK := pullback.fst π (specMap A K) with hfK
    set FK : (Limits.pullback π (specMap A K)).Modules := (Scheme.Modules.pullback fK).obj F with hFK
    set SK := (𝒱.pullback π K).sectionsOf (pullback.snd π (specMap A K)) FK with hSK
    let η := (Scheme.Modules.pullbackPushforwardAdjunction fK).unit.app F
    letI := moduleSectionsOfHom π F 𝒱.U0
    letI := moduleSectionsOfHom π F 𝒱.U1
    letI := moduleSectionsOfHom π F (𝒱.U0 ⊓ 𝒱.U1)
    letI := moduleSectionsOfHom (pullback.snd π (specMap A K)) FK (fK ⁻¹ᵁ 𝒱.U0)
    letI := moduleSectionsOfHom (pullback.snd π (specMap A K)) FK (fK ⁻¹ᵁ 𝒱.U1)
    letI := moduleSectionsOfHom (pullback.snd π (specMap A K)) FK (fK ⁻¹ᵁ (𝒱.U0 ⊓ 𝒱.U1))

    obtain ⟨ε0, hε0⟩ := exists_linearEquiv_sections_baseChange_of_locallyTrivial π F htriv 𝒱.U0
      𝒱.isAffineOpen_U0 K
    obtain ⟨ε1, hε1⟩ := exists_linearEquiv_sections_baseChange_of_locallyTrivial π F htriv 𝒱.U1
      𝒱.isAffineOpen_U1 K
    obtain ⟨ε01, hε01⟩ := exists_linearEquiv_sections_baseChange_of_locallyTrivial π F htriv (𝒱.U0 ⊓ 𝒱.U1)
      𝒱.isAffineOpen_inf K

    let e0 : K ⊗[A] (S.M0 × S.M1) ≃ₗ[K] (SK.M0 × SK.M1) :=
      (TensorProduct.prodRight A K K S.M0 S.M1).trans (ε0.prodCongr ε1)
    let e1 : K ⊗[A] S.M01 ≃ₗ[K] SK.M01 := ε01
    have hr0 : ∀ s : S.M0, SK.r0 (ε0 ((1 : K) ⊗ₜ[A] s)) = ε01 ((1 : K) ⊗ₜ[A] (S.r0 s)) := by
      intro s
      rw [hε0, hε01]
      exact (Hom.app_presheaf_map η (homOfLE inf_le_left) s).symm
    have hr1 : ∀ s : S.M1, SK.r1 (ε1 ((1 : K) ⊗ₜ[A] s)) = ε01 ((1 : K) ⊗ₜ[A] (S.r1 s)) := by
      intro s
      rw [hε1, hε01]
      exact (Hom.app_presheaf_map η (homOfLE inf_le_right) s).symm
    have hcomm : SK.cechDiff ∘ₗ e0.toLinearMap = e1.toLinearMap ∘ₗ S.cechDiff.baseChange K := by
      refine LinearMap.ext fun x => ?_
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
      | tmul k x => ?_
      obtain ⟨s0, s1⟩ := x
      have hk : ∀ {N : Type u} [AddCommGroup N] [Module A N] (y : N),
          (k ⊗ₜ[A] y : K ⊗[A] N) = k • ((1 : K) ⊗ₜ[A] y) := fun y => by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
      rw [hk, _root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul]
      congr 1
      have he0 : e0 ((1 : K) ⊗ₜ[A] (s0, s1)) = (ε0 ((1 : K) ⊗ₜ[A] s0), ε1 ((1 : K) ⊗ₜ[A] s1)) := by
        simp only [e0, LinearEquiv.trans_apply, TensorProduct.prodRight_tmul]
        rfl
      have he1 : ∀ y, e1 y = ε01 y := fun _ => rfl
      rw [he0, he1, LinearMap.baseChange_tmul, TwoChartCech.Sections.cechDiff_apply,
        TwoChartCech.Sections.cechDiff_apply]
      dsimp only
      rw [TensorProduct.tmul_sub, hr0, hr1]
      exact (map_sub ε01 _ _).symm
    have key := TwoChartCech.surjective_baseChange_and_finrank_ker_of_comm S.cechDiff SK.cechDiff e0 e1 hcomm
    refine ⟨key.1 ?_, key.2.trans hH0⟩
    rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
    exact hH1

  obtain ⟨hproj, -, hrank⟩ := TwoChartCech.Mumford.projective_ker_of_fibre_surjective S.cechDiff
    (fun K _ _ => (hsq K).1)

  obtain ⟨e0, he0⟩ := exists_linearEquiv_sectionsOf_H0 𝒱 π F
  let e : globalSectionsModule π F ≃ₗ[A] LinearMap.ker S.cechDiff := (globalSectionsEquiv π F).trans e0
  haveI : Module.Projective A (globalSectionsModule π F) := Module.Projective.of_equiv e.symm
  haveI : Module.Finite A (globalSectionsModule π F) := Module.Finite.equiv e.symm
  have hrk : ∀ (K : Type u) [Field K] [Algebra A K],
      Module.finrank K (K ⊗[A] globalSectionsModule π F) = n := by
    intro K _ _
    rw [(LinearEquiv.baseChange A K _ _ e).finrank_eq, hrank K, (hsq K).2]

  have hLF := isLocallyFreeOfRank_tilde (R := .of A) (globalSectionsModule π F) n hrk
  haveI := isIso_fromTildeGamma_pushforward_of_locallyTrivial π 𝒱 F htriv
  exact IsLocallyFreeOfRank.of_iso (asIso (Scheme.Modules.fromTildeΓ (R := .of A)
    ((Scheme.Modules.pushforward π).obj F))) hLF

end AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry.Scheme.Modules _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isLocallyFreeOfRank_pushforward_of_twoAffineOpenCover.AlgebraicGeometry.Scheme.Modules in
theorem solution
    {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} (π : X ⟶ Spec (.of A)) [Flat π]
    (𝒱 : X.TwoAffineOpenCover) (F : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj F ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (hfin : Module.Finite A (𝒱.sectionsOf π F).H0 ∧ Module.Finite A (𝒱.sectionsOf π F).H1) (n : ℕ)
    (exists_place_above₆ : ∀ (K : Type u) [Field K] [Algebra A K],
      Subsingleton ((𝒱.pullback π K).sectionsOf (pullback.snd π (Scheme.TwoAffineOpenCover.specMap A K))
        ((Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap A K))).obj F)).H1 ∧
      Module.finrank K ((𝒱.pullback π K).sectionsOf (pullback.snd π (Scheme.TwoAffineOpenCover.specMap A K))
        ((Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap A K))).obj F)).H0 = n) :
    Scheme.Modules.IsLocallyFreeOfRank n ((Scheme.Modules.pushforward π).obj F) :=
  isLocallyFreeOfRank_pushforward_of_twoAffineOpenCover_aux π 𝒱 F htriv hfin n exists_place_above₆

end S_AlgebraicGeometry_Scheme_Modules_isLocallyFreeOfRank_pushforward_of_twoAffineOpenCover
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TensorProduct

theorem AlgebraicGeometry.Scheme.Modules.isLocallyFreeOfRank_pushforward_of_twoAffineOpenCover
    {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} (π : X ⟶ Spec (.of A)) [Flat π]
    (𝒱 : X.TwoAffineOpenCover) (F : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj F ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (hfin : Module.Finite A (𝒱.sectionsOf π F).H0 ∧ Module.Finite A (𝒱.sectionsOf π F).H1) (n : ℕ)
    (exists_place_above₆ : ∀ (K : Type u) [Field K] [Algebra A K],
      Subsingleton ((𝒱.pullback π K).sectionsOf (pullback.snd π (Scheme.TwoAffineOpenCover.specMap A K))
        ((Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap A K))).obj F)).H1 ∧
      Module.finrank K ((𝒱.pullback π K).sectionsOf (pullback.snd π (Scheme.TwoAffineOpenCover.specMap A K))
        ((Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap A K))).obj F)).H0 = n) :
    Scheme.Modules.IsLocallyFreeOfRank n ((Scheme.Modules.pushforward π).obj F) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isLocallyFreeOfRank_pushforward_of_twoAffineOpenCover.solution
end
section

namespace FermatProofs.S_AlgebraicGeometry_RelPicard_isLocallyFreeOfRank_pushforward_of_forall_fibre_of_finiteType
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra CategoryTheory.MonoidalCategory AlgebraicGeometry.SmoothProperCurve"

theorem solution
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (A : Type u) [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (F : (pullback c (Spec.map (CommRingCat.ofHom (algebraMap R A)))).Modules)
    (hF : Scheme.Modules.IsInvertible F) (n : ℕ)
    (exists_place_above₆ : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
      (𝒲 : (pullback (pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R A)))) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c (Spec.map (CommRingCat.ofHom (algebraMap R A))) s)
        (fibreModule c (Spec.map (CommRingCat.ofHom (algebraMap R A))) s F)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c (Spec.map (CommRingCat.ofHom (algebraMap R A))) s)
          (fibreModule c (Spec.map (CommRingCat.ofHom (algebraMap R A))) s F)).H0 = n) :
    Scheme.Modules.IsLocallyFreeOfRank n
      ((Scheme.Modules.pushforward (pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R A))))).obj F) := by

  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  haveI : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  haveI : Flat (pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R A)))) := inferInstance

  obtain ⟨𝔉, -⟩ := h𝔉 0
  obtain ⟨𝔉A, -, -, -, -⟩ := 𝔉.exists_baseChange A
  have hfin := 𝔉A.finite_H0_H1_sectionsOf F hF.exists_trivialization

  exact Scheme.Modules.isLocallyFreeOfRank_pushforward_of_twoAffineOpenCover
    (pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R A)))) 𝔉A.twoAffineOpenCover F
    hF.exists_trivialization hfin n
    (fun K _ _ => exists_place_above₆ K (Scheme.TwoAffineOpenCover.specMap A K)
      (𝔉A.twoAffineOpenCover.pullback (pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R A)))) K))
end S_AlgebraicGeometry_RelPicard_isLocallyFreeOfRank_pushforward_of_forall_fibre_of_finiteType
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra MonoidalCategory
  AlgebraicGeometry.SmoothProperCurve

theorem AlgebraicGeometry.RelPicard.isLocallyFreeOfRank_pushforward_of_forall_fibre_of_finiteType
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (A : Type u) [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (F : (pullback c (Spec.map (CommRingCat.ofHom (algebraMap R A)))).Modules)
    (hF : Scheme.Modules.IsInvertible F) (n : ℕ)
    (exists_place_above₆ : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
      (𝒲 : (pullback (pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R A)))) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c (Spec.map (CommRingCat.ofHom (algebraMap R A))) s)
        (fibreModule c (Spec.map (CommRingCat.ofHom (algebraMap R A))) s F)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c (Spec.map (CommRingCat.ofHom (algebraMap R A))) s)
          (fibreModule c (Spec.map (CommRingCat.ofHom (algebraMap R A))) s F)).H0 = n) :
    Scheme.Modules.IsLocallyFreeOfRank n
      ((Scheme.Modules.pushforward (pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R A))))).obj F) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_isLocallyFreeOfRank_pushforward_of_forall_fibre_of_finiteType.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isLocallyFreeOfRank_pushforward_of_forall_exists_isPullback

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isLocallyFreeOfRank_pushforward_of_forall_exists_isPullback.AlgebraicGeometry Opposite TopologicalSpace"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Modules.pushforward Scheme.Modules.pullback IsAffineOpen.fromSpec_top isPullback_morphismRestrict IsAffineOpen.SpecMap_appLE_fromSpec LocallyOfFiniteType Spec Spec.map Scheme Scheme.isoSpec_Spec_inv isAffineOpen_top IsAffineOpen Scheme.Modules Scheme.ΓSpecIso Scheme.Modules.IsLocallyFreeOfRank Scheme.TwoAffineOpenCover"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.pushforward Modules.pullback mk Γ isoSpec_Spec_inv isoSpec Modules Opens ΓSpecIso Modules.IsLocallyFreeOfRank TwoAffineOpenCover"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "pushforwardCongr pushforward pushforwardComp pullback pushforwardId restrictFunctorIsoPullback pullbackCongr pullbackPushforwardAdjunction pullbackComp IsLocallyFreeOfRank pushforwardRestrictIso IsLocallyFreeOfRank.of_forall_exists_opens IsLocallyFreeOfRank.of_iso"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

section iso
variable {Y Y' : Scheme.{u}} (e : Y ≅ Y')

noncomputable def pushforwardIsoEquivalence : Y.Modules ≌ Y'.Modules :=
  CategoryTheory.Equivalence.mk (pushforward e.hom) (pushforward e.inv)
    ((pushforwardId Y).symm ≪≫ pushforwardCongr e.hom_inv_id.symm ≪≫ (pushforwardComp e.hom e.inv).symm)
    (pushforwardComp e.inv e.hom ≪≫ pushforwardCongr e.inv_hom_id ≪≫ pushforwardId Y')

noncomputable def pullbackIsoPushforwardInv : pullback e.hom ≅ pushforward e.inv :=
  (pullbackPushforwardAdjunction e.hom).leftAdjointUniq (pushforwardIsoEquivalence e).symm.toAdjunction

end iso

theorem isLocallyFreeOfRank_pushforward_of_forall_exists_isPullback_aux
    {X T : Scheme.{u}} (π : X ⟶ T) (F : X.Modules) (n : ℕ)
    (h : ∀ y : T, ∃ (W : T.Opens), y ∈ W ∧ ∃ (W' X' : Scheme.{u}) (e : W' ≅ W.toScheme) (π' : X' ⟶ W')
      (g' : X' ⟶ X), IsPullback g' π' π (e.hom ≫ W.ι) ∧
        IsLocallyFreeOfRank n ((pushforward π').obj ((pullback g').obj F))) :
    IsLocallyFreeOfRank n ((pushforward π).obj F) := by
  apply IsLocallyFreeOfRank.of_forall_exists_opens
  intro y
  obtain ⟨W, hy, W', X', e, π', g', hcart₀, hLF⟩ := h y
  have hcart : IsPullback g' (π' ≫ e.hom) π W.ι :=
    hcart₀.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  refine ⟨W, hy, ?_⟩

  have hres := isPullback_morphismRestrict π W
  let θ : X' ≅ (π ⁻¹ᵁ W).toScheme := IsPullback.isoIsPullback _ _ hcart hres.flip
  have hθ₁ : θ.hom ≫ (π ⁻¹ᵁ W).ι = g' := IsPullback.isoIsPullback_hom_fst _ _ hcart hres.flip
  have hθ₂ : θ.hom ≫ (π ∣_ W) = π' ≫ e.hom := IsPullback.isoIsPullback_hom_snd _ _ hcart hres.flip

  have h1 : IsLocallyFreeOfRank n ((pushforward (π' ≫ e.hom)).obj ((pullback g').obj F)) := by
    have := hLF.pullback e.inv
    refine IsLocallyFreeOfRank.of_iso ?_ this
    exact ((pullbackIsoPushforwardInv e.symm).app _) ≪≫ ((pushforwardComp π' e.hom).app _)

  have h2 : IsLocallyFreeOfRank n ((pushforward (π ∣_ W)).obj ((pullback (π ⁻¹ᵁ W).ι).obj F)) := by

    have h1' : IsLocallyFreeOfRank n
        ((pushforward (θ.hom ≫ (π ∣_ W))).obj ((pullback (θ.hom ≫ (π ⁻¹ᵁ W).ι)).obj F)) := by
      refine IsLocallyFreeOfRank.of_iso ?_ h1
      exact (pushforwardCongr hθ₂.symm).app _ ≪≫ (pushforward _).mapIso ((pullbackCongr hθ₁.symm).app _)
    refine IsLocallyFreeOfRank.of_iso ?_ h1'
    refine ((pushforwardComp θ.hom (π ∣_ W)).symm.app _) ≪≫ (pushforward (π ∣_ W)).mapIso ?_

    refine (pushforward θ.hom).mapIso ((pullbackComp θ.hom (π ⁻¹ᵁ W).ι).symm.app F) ≪≫ ?_

    haveI : (pullback θ.hom).IsEquivalence := by
      haveI : (pushforward θ.inv).IsEquivalence := (pushforwardIsoEquivalence θ.symm).isEquivalence_functor
      exact Functor.isEquivalence_of_iso (pullbackIsoPushforwardInv θ).symm
    exact (asIso ((pullbackPushforwardAdjunction θ.hom).unit.app ((pullback (π ⁻¹ᵁ W).ι).obj F))).symm

  refine IsLocallyFreeOfRank.of_iso ?_ h2
  exact (pushforward (π ∣_ W)).mapIso ((restrictFunctorIsoPullback (π ⁻¹ᵁ W).ι).symm.app F) ≪≫
    (pushforwardRestrictIso π W).app F ≪≫ (restrictFunctorIsoPullback W.ι).app _

theorem exists_iso_pullback_of_isPullback_aux
    {X T X' W' Z : Scheme.{u}} (π : X ⟶ T) (π' : X' ⟶ W') (g' : X' ⟶ X) (j : W' ⟶ T)
    (hcart : IsPullback g' π' π j) (s : Z ⟶ W') :
    ∃ φ : Limits.pullback π (s ≫ j) ≅ Limits.pullback π' s,
      φ.hom ≫ Limits.pullback.snd π' s = Limits.pullback.snd π (s ≫ j) ∧
      φ.hom ≫ Limits.pullback.fst π' s ≫ g' = Limits.pullback.fst π (s ≫ j) ∧
      ∀ G : X.Modules, Nonempty ((pullback (Limits.pullback.fst π (s ≫ j))).obj G ≅
        (pullback φ.hom).obj ((pullback (Limits.pullback.fst π' s)).obj ((pullback g').obj G))) := by

  have norms_le_uniformBound : IsPullback (Limits.pullback.fst π' s ≫ g') (Limits.pullback.snd π' s) π (s ≫ j) :=
    (IsPullback.of_hasPullback π' s).paste_horiz hcart
  let φ : Limits.pullback π (s ≫ j) ≅ Limits.pullback π' s :=
    (IsPullback.of_hasPullback π (s ≫ j)).isoIsPullback _ _ norms_le_uniformBound
  have hφ₁ : φ.hom ≫ Limits.pullback.fst π' s ≫ g' = Limits.pullback.fst π (s ≫ j) :=
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  have hφ₂ : φ.hom ≫ Limits.pullback.snd π' s = Limits.pullback.snd π (s ≫ j) :=
    IsPullback.isoIsPullback_hom_snd _ _ _ _
  refine ⟨φ, hφ₂, hφ₁, fun G => ⟨?_⟩⟩
  exact (pullbackCongr hφ₁.symm).app G ≪≫ (pullbackComp _ _).symm.app G ≪≫
    (pullback φ.hom).mapIso ((pullbackComp _ _).symm.app G)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Modules.pushforward Scheme.Modules.pullback IsAffineOpen.fromSpec_top isPullback_morphismRestrict IsAffineOpen.SpecMap_appLE_fromSpec LocallyOfFiniteType Spec Spec.map Scheme Scheme.isoSpec_Spec_inv isAffineOpen_top IsAffineOpen Scheme.Modules Scheme.ΓSpecIso Scheme.Modules.IsLocallyFreeOfRank Scheme.TwoAffineOpenCover"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.pushforward Modules.pullback mk Γ isoSpec_Spec_inv isoSpec Modules Opens ΓSpecIso Modules.IsLocallyFreeOfRank TwoAffineOpenCover"
namespace TwoAffineOpenCover
p2m_export "AlgebraicGeometry.Scheme.TwoAffineOpenCover" "specMap algebraOfHom pullback mk"
p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicGeometry.Scheme AlgebraicGeometry"

theorem exists_isPullback_snd_specMap_algebraOfHom_aux
    {R : Type u} [CommRing R] {C T : Scheme.{u}} (c : C ⟶ Spec (.of R)) (t : T ⟶ Spec (.of R))
    (W : T.Opens) (hW : IsAffineOpen W) :
    letI := algebraOfHom t W
    ∃ g' : Limits.pullback c (specMap R Γ(T, W)) ⟶ Limits.pullback c t,
      IsPullback g' (Limits.pullback.snd c (specMap R Γ(T, W))) (Limits.pullback.snd c t) hW.fromSpec ∧
        g' ≫ Limits.pullback.fst c t = Limits.pullback.fst c (specMap R Γ(T, W)) := by
  letI := algebraOfHom t W

  have key : hW.fromSpec ≫ t = specMap R Γ(T, W) := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec t (isAffineOpen_top _) hW (le_top (a := W))
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h

    change _ = Spec.map (CommRingCat.ofHom ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appLE ⊤ W le_top).hom)
    rw [CommRingCat.ofHom_hom]
    exact h.symm
  let e₁ : Limits.pullback (Limits.pullback.snd c t) hW.fromSpec ≅ Limits.pullback c (specMap R Γ(T, W)) :=
    pullbackLeftPullbackSndIso c t hW.fromSpec ≪≫ Limits.pullback.congrHom rfl key
  have h1 : IsPullback (Limits.pullback.fst (Limits.pullback.snd c t) hW.fromSpec)
      (Limits.pullback.snd (Limits.pullback.snd c t) hW.fromSpec) (Limits.pullback.snd c t) hW.fromSpec :=
    IsPullback.of_hasPullback _ _
  refine ⟨e₁.inv ≫ Limits.pullback.fst (Limits.pullback.snd c t) hW.fromSpec, ?_, ?_⟩
  swap
  · rw [Category.assoc, Iso.inv_comp_eq]
    simp only [e₁, Iso.trans_hom, Category.assoc, Limits.pullback.congrHom_hom]
    delta CategoryTheory.Limits.pullback.map
    rw [Limits.pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst]
  refine h1.of_iso e₁ (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) ?_ (by simp) (by simp)
  simp only [e₁, Iso.trans_hom, Iso.refl_hom, Category.comp_id, Category.assoc, Limits.pullback.congrHom_hom]
  delta CategoryTheory.Limits.pullback.map
  rw [Limits.pullback.lift_snd, Category.comp_id, pullbackLeftPullbackSndIso_hom_snd]

theorem finiteType_algebraOfHom_aux {R : Type u} [CommRing R] {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
    [LocallyOfFiniteType t] (W : T.Opens) (hW : IsAffineOpen W) :
    letI := algebraOfHom t W
    Algebra.FiniteType R Γ(T, W) := by
  letI := algebraOfHom t W
  have h : (t.appLE ⊤ W le_top).hom.FiniteType :=
    t.finiteType_appLE (isAffineOpen_top _) hW le_top
  have h' : (Scheme.ΓSpecIso (.of R)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.surjective
  rw [← RingHom.finiteType_algebraMap]
  exact h.comp h'

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

open _root_.AlgebraicGeometry.Scheme.Modules _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isLocallyFreeOfRank_pushforward_of_forall_exists_isPullback.AlgebraicGeometry.Scheme.Modules in
theorem solution
    {X T : Scheme.{u}} (π : X ⟶ T) (F : X.Modules) (n : ℕ)
    (h : ∀ y : T, ∃ (W : T.Opens), y ∈ W ∧ ∃ (W' X' : Scheme.{u}) (e : W' ≅ W.toScheme) (π' : X' ⟶ W')
      (g' : X' ⟶ X), IsPullback g' π' π (e.hom ≫ W.ι) ∧
        Scheme.Modules.IsLocallyFreeOfRank n
          ((Scheme.Modules.pushforward π').obj ((Scheme.Modules.pullback g').obj F))) :
    Scheme.Modules.IsLocallyFreeOfRank n ((Scheme.Modules.pushforward π).obj F) :=
  isLocallyFreeOfRank_pushforward_of_forall_exists_isPullback_aux π F n h

end S_AlgebraicGeometry_Scheme_Modules_isLocallyFreeOfRank_pushforward_of_forall_exists_isPullback
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.isLocallyFreeOfRank_pushforward_of_forall_exists_isPullback
    {X T : Scheme.{u}} (π : X ⟶ T) (F : X.Modules) (n : ℕ)
    (h : ∀ y : T, ∃ (W : T.Opens), y ∈ W ∧ ∃ (W' X' : Scheme.{u}) (e : W' ≅ W.toScheme) (π' : X' ⟶ W')
      (g' : X' ⟶ X), IsPullback g' π' π (e.hom ≫ W.ι) ∧
        Scheme.Modules.IsLocallyFreeOfRank n
          ((Scheme.Modules.pushforward π').obj ((Scheme.Modules.pullback g').obj F))) :
    Scheme.Modules.IsLocallyFreeOfRank n ((Scheme.Modules.pushforward π).obj F) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isLocallyFreeOfRank_pushforward_of_forall_exists_isPullback.solution
end
section

namespace FermatProofs.S_AlgebraicGeometry_RelPicard_isLocallyFreeOfRank_pushforward_of_forall_fibre
attribute [-instance] AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra CategoryTheory.MonoidalCategory AlgebraicGeometry.SmoothProperCurve"

theorem solution
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (F : (pullback c t).Modules) (hF : Scheme.Modules.IsInvertible F) (n : ℕ)
    (exists_place_above₆ : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H0 = n) :
    Scheme.Modules.IsLocallyFreeOfRank n ((Scheme.Modules.pushforward (pullback.snd c t)).obj F) := by

  refine Scheme.Modules.isLocallyFreeOfRank_pushforward_of_forall_exists_isPullback (pullback.snd c t) F n ?_
  intro y
  obtain ⟨W, hW, hyW, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
    (show y ∈ (⊤ : T.Opens) from trivial)
  letI := Scheme.TwoAffineOpenCover.algebraOfHom t W
  haveI : Algebra.FiniteType R Γ(T, W) := Scheme.TwoAffineOpenCover.finiteType_algebraOfHom t W hW
  obtain ⟨g', hcart, -⟩ := Scheme.TwoAffineOpenCover.exists_isPullback_snd_specMap_algebraOfHom c t W hW
  refine ⟨W, hyW, Spec (CommRingCat.of Γ(T, W)),
    pullback c (Spec.map (CommRingCat.ofHom (algebraMap R Γ(T, W)))), hW.isoSpec.symm,
    pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R Γ(T, W)))), g', hcart, ?_⟩

  refine isLocallyFreeOfRank_pushforward_of_forall_fibre_of_finiteType R c ε h𝔉 Γ(T, W)
    ((Scheme.Modules.pullback g').obj F) (hF.pullback g') n ?_

  intro k _ s 𝒲
  obtain ⟨φ, hφ, -, hmod⟩ := Scheme.Modules.exists_iso_pullback_of_isPullback (pullback.snd c t)
    (pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R Γ(T, W))))) g' hW.fromSpec hcart s
  obtain ⟨𝒱, -, -, ⟨e0⟩, ⟨e1⟩⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
    (fibreAt c t (s ≫ hW.fromSpec))
    (fibreAt c (Spec.map (CommRingCat.ofHom (algebraMap R Γ(T, W)))) s) φ hφ 𝒲
    (fibreModule c (Spec.map (CommRingCat.ofHom (algebraMap R Γ(T, W)))) s ((Scheme.Modules.pullback g').obj F))
    (fibreModule c t (s ≫ hW.fromSpec) F) (hmod F).some
  obtain ⟨h1, h0⟩ := exists_place_above₆ k (s ≫ hW.fromSpec) 𝒱
  exact ⟨e1.symm.toEquiv.subsingleton, e0.finrank_eq ▸ h0⟩
end S_AlgebraicGeometry_RelPicard_isLocallyFreeOfRank_pushforward_of_forall_fibre
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra MonoidalCategory
  AlgebraicGeometry.SmoothProperCurve
theorem AlgebraicGeometry.RelPicard.isLocallyFreeOfRank_pushforward_of_forall_fibre
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (F : (pullback c t).Modules) (hF : Scheme.Modules.IsInvertible F) (n : ℕ)
    (exists_place_above₆ : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H0 = n) :
    Scheme.Modules.IsLocallyFreeOfRank n ((Scheme.Modules.pushforward (pullback.snd c t)).obj F) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_isLocallyFreeOfRank_pushforward_of_forall_fibre.solution
end
