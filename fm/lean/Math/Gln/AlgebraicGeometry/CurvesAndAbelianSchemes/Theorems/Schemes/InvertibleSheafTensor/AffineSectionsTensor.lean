import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.TensorProduct
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.FrameOfTrivialisation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.Tensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.LocallyTrivialQuasicoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_bijective_lift_tensorSectionsBilin
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry TensorProduct"

noncomputable section

namespace InvertibleTensorSections

variable {X : Scheme.{u}}

section BasicOpen

variable (N : X.Modules) (U : X.Opens) (f : Γ(X, U))

@[reducible] def moduleOnBasicOpen : Module Γ(X, U) Γ(N, X.basicOpen f) :=
  Module.compHom Γ(N, X.basicOpen f) (algebraMap Γ(X, U) Γ(X, X.basicOpen f))

attribute [local instance] moduleOnBasicOpen

scoped instance isScalarTower_moduleOnBasicOpen : IsScalarTower Γ(X, U) Γ(X, X.basicOpen f) Γ(N, X.basicOpen f) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

def restrictToBasicOpen : Γ(N, U) →ₗ[Γ(X, U)] Γ(N, X.basicOpen f) where
  toFun := N.presheaf.map (homOfLE (X.basicOpen_le f)).op
  map_add' x y := map_add _ x y
  map_smul' a x := Scheme.Modules.map_smul N (homOfLE (X.basicOpen_le f)) a x

theorem restrictToBasicOpen_apply (x : Γ(N, U)) : restrictToBasicOpen N U f x = N.presheaf.map (homOfLE (X.basicOpen_le f)).op x := rfl

def toSpecTop (X : Scheme.{u}) : X ⟶ Spec (.of Γ(X, ⊤)) := X.toSpecΓ

theorem isLocalizedModule_restrictToBasicOpen (hN : Scheme.Modules.IsInvertible N) (hU : IsAffineOpen U) :
    IsLocalizedModule (Submonoid.powers f) (restrictToBasicOpen N U f) := by
  haveI : IsLocalization.Away f Γ(X, X.basicOpen f) := hU.isLocalization_basicOpen f
  obtain ⟨h1, h2⟩ :=
    (OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial (toSpecTop X) N hN.1) ⟨U, hU⟩ f
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, n, rfl⟩
    rw [Module.End.isUnit_iff]
    have hu : IsUnit (algebraMap Γ(X, U) Γ(X, X.basicOpen f) (f ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit f).pow n
    have := hu.smul_bijective (β := Γ(N, X.basicOpen f))
    convert this using 1
  · intro y
    obtain ⟨n, x, hx⟩ := h1 y
    exact ⟨⟨x, ⟨f ^ n, n, rfl⟩⟩, hx.symm⟩
  · intro x₁ x₂ h
    have h0 : N.presheaf.map (homOfLE (X.basicOpen_le f)).op (x₁ - x₂) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr h
    obtain ⟨n, hn⟩ := h2 (x₁ - x₂) h0
    refine ⟨⟨f ^ n, n, rfl⟩, ?_⟩
    rw [Submonoid.smul_def, Submonoid.smul_def, ← sub_eq_zero, ← smul_sub]
    exact hn

end BasicOpen

attribute [local instance] moduleOnBasicOpen

section Theta

variable (L M : X.Modules)

abbrev theta (U : X.Opens) : Γ(L, U) ⊗[Γ(X, U)] Γ(M, U) →ₗ[Γ(X, U)] Γ(L ⊗ M, U) :=
  TensorProduct.lift (Scheme.Modules.tensorSectionsBilin L M U)

theorem theta_tmul (U : X.Opens) (s : Γ(L, U)) (t : Γ(M, U)) :
    theta L M U (s ⊗ₜ t) = Scheme.Modules.tensorSections s t := by
  simp [theta]

variable (U : X.Opens) (f : Γ(X, U))

def tensorBasicOpenMap : Γ(L, X.basicOpen f) ⊗[Γ(X, U)] Γ(M, X.basicOpen f) →ₗ[Γ(X, U)] Γ(L ⊗ M, X.basicOpen f) :=
  TensorProduct.lift
    (LinearMap.mk₂ Γ(X, U) (fun x y => Scheme.Modules.tensorSections x y)
      (fun x₁ x₂ y => Scheme.Modules.tensorSections_add_left x₁ x₂ y)
      (fun a x y => by
        try dsimp only
        rw [← algebraMap_smul Γ(X, X.basicOpen f) a x, Scheme.Modules.tensorSections_smul_left,
          algebraMap_smul])
      (fun x y₁ y₂ => Scheme.Modules.tensorSections_add_right x y₁ y₂)
      (fun a x y => by
        try dsimp only
        rw [← algebraMap_smul Γ(X, X.basicOpen f) a y, Scheme.Modules.tensorSections_smul_right,
          algebraMap_smul]))

theorem tensorBasicOpenMap_tmul (x : Γ(L, X.basicOpen f)) (y : Γ(M, X.basicOpen f)) :
    tensorBasicOpenMap L M U f (x ⊗ₜ y) = Scheme.Modules.tensorSections x y := rfl

theorem tensorBasicOpenMap_comp_map :
    tensorBasicOpenMap L M U f ∘ₗ TensorProduct.map (restrictToBasicOpen L U f) (restrictToBasicOpen M U f) = restrictToBasicOpen (L ⊗ M) U f ∘ₗ theta L M U := by
  refine TensorProduct.ext' fun s t => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, tensorBasicOpenMap_tmul, theta_tmul,
    restrictToBasicOpen_apply, restrictToBasicOpen_apply, restrictToBasicOpen_apply]
  exact (Scheme.Modules.map_homOfLE_tensorSections (X.basicOpen_le f) s t).symm

theorem tensorBasicOpenMap_bijective_of (hU : IsAffineOpen U)
    (h : Function.Bijective (theta L M (X.basicOpen f))) : Function.Bijective (tensorBasicOpenMap L M U f) := by
  haveI : IsLocalization.Away f Γ(X, X.basicOpen f) := hU.isLocalization_basicOpen f
  let e : Γ(L, X.basicOpen f) ⊗[Γ(X, X.basicOpen f)] Γ(M, X.basicOpen f) ≃ₗ[Γ(X, U)]
      Γ(L, X.basicOpen f) ⊗[Γ(X, U)] Γ(M, X.basicOpen f) :=
    (IsLocalization.moduleTensorEquiv (Submonoid.powers f) Γ(X, X.basicOpen f)
      Γ(L, X.basicOpen f) Γ(M, X.basicOpen f)).restrictScalars Γ(X, U)
  have he : ∀ x y, e (x ⊗ₜ[Γ(X, X.basicOpen f)] y) = x ⊗ₜ[Γ(X, U)] y := fun x y => rfl

  have hcomp : ∀ z, tensorBasicOpenMap L M U f (e z) = theta L M (X.basicOpen f) z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul x y => rw [he, tensorBasicOpenMap_tmul, theta_tmul]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  have hfun : (tensorBasicOpenMap L M U f : _ → _) = theta L M (X.basicOpen f) ∘ e.symm := by
    funext z
    rw [Function.comp_apply, ← hcomp, LinearEquiv.apply_symm_apply]
  rw [hfun]
  exact h.comp e.symm.bijective

end Theta

section Frames

variable {L M : X.Modules} {D : X.Opens}

theorem res_self (N : X.Modules) (s : Γ(N, D)) : N.presheaf.map (homOfLE (le_refl D)).op s = s := by
  have : (homOfLE (le_refl D)).op = 𝟙 (Opposite.op D) := Subsingleton.elim _ _
  rw [this, N.presheaf.map_id]
  rfl

theorem bijective_smul_of_isFrameOn {N : X.Modules} {s : Γ(N, D)} (hs : Scheme.Modules.IsFrameOn s D) :
    Function.Bijective fun g : Γ(X, D) => g • s := by
  have h := hs.bijective (le_refl D) (le_refl D)
  rwa [res_self] at h

theorem theta_bijective_of_isFrameOn {s : Γ(L, D)} {t : Γ(M, D)}
    (hs : Scheme.Modules.IsFrameOn s D) (ht : Scheme.Modules.IsFrameOn t D) :
    Function.Bijective (theta L M D) := by
  have hst := bijective_smul_of_isFrameOn (hs.tensorSections ht)
  let σ : Γ(X, D) ≃ₗ[Γ(X, D)] Γ(L, D) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(X, D) Γ(L, D) s) (bijective_smul_of_isFrameOn hs)
  let τ : Γ(X, D) ≃ₗ[Γ(X, D)] Γ(M, D) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(X, D) Γ(M, D) t) (bijective_smul_of_isFrameOn ht)
  let ρ : Γ(X, D) ≃ₗ[Γ(X, D)] Γ(L ⊗ M, D) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(X, D) Γ(L ⊗ M, D) (Scheme.Modules.tensorSections s t))
      hst
  have key : theta L M D ∘ₗ (TensorProduct.congr σ τ).toLinearMap =
      ρ.toLinearMap ∘ₗ (TensorProduct.lid Γ(X, D) Γ(X, D)).toLinearMap := by
    refine TensorProduct.ext' fun g h => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul, TensorProduct.lid_tmul,
      σ, τ, ρ, LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply, theta_tmul,
      Scheme.Modules.tensorSections_smul_left, Scheme.Modules.tensorSections_smul_right, smul_eq_mul, mul_smul]
    exact smul_comm _ _ _
  have hθ : theta L M D = (ρ.toLinearMap ∘ₗ (TensorProduct.lid Γ(X, D) Γ(X, D)).toLinearMap) ∘ₗ
      (TensorProduct.congr σ τ).symm.toLinearMap := by
    rw [← key, LinearMap.comp_assoc]
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [hθ]
  exact (ρ.bijective.comp (TensorProduct.lid Γ(X, D) Γ(X, D)).bijective).comp
    (TensorProduct.congr σ τ).symm.bijective

theorem exists_basicOpen_isFrameOn (hL : Scheme.Modules.IsInvertible L) (hM : Scheme.Modules.IsInvertible M)
    (U : X.Opens) (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    ∃ f : Γ(X, U), x ∈ X.basicOpen f ∧
      (∃ s : Γ(L, X.basicOpen f), Scheme.Modules.IsFrameOn s (X.basicOpen f)) ∧
      (∃ t : Γ(M, X.basicOpen f), Scheme.Modules.IsFrameOn t (X.basicOpen f)) := by
  obtain ⟨WL, hxL, ⟨eL⟩⟩ := hL.1 x
  obtain ⟨WM, hxM, ⟨eM⟩⟩ := hM.1 x
  obtain ⟨sL, hsL⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit WL eL
  obtain ⟨sM, hsM⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit WM eM
  obtain ⟨f, hfle, hxf⟩ := hU.exists_basicOpen_le (⟨x, (⟨hxL, hxM⟩ : x ∈ WL ⊓ WM)⟩ : (WL ⊓ WM : X.Opens)) hx
  refine ⟨f, hxf, ⟨L.presheaf.map (homOfLE (hfle.trans inf_le_left)).op sL, ?_⟩,
    ⟨M.presheaf.map (homOfLE (hfle.trans inf_le_right)).op sM, ?_⟩⟩
  · exact (hsL.map (homOfLE (hfle.trans inf_le_left))).mono (hfle.trans inf_le_left)
  · exact (hsM.map (homOfLE (hfle.trans inf_le_right))).mono (hfle.trans inf_le_right)

end Frames

section Global

variable {L M : X.Modules}

theorem main (hL : Scheme.Modules.IsInvertible L) (hM : Scheme.Modules.IsInvertible M) (U : X.affineOpens) :
    Function.Bijective (theta L M U) := by

  let s : Set Γ(X, U) := {f | (∃ s : Γ(L, X.basicOpen f), Scheme.Modules.IsFrameOn s (X.basicOpen f)) ∧
    (∃ t : Γ(M, X.basicOpen f), Scheme.Modules.IsFrameOn t (X.basicOpen f))}
  have hspan : Ideal.span s = ⊤ := by
    rw [← U.2.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨f, hxf, hfL, hfM⟩ := exists_basicOpen_isFrameOn hL hM (U : X.Opens) U.2 hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, hfL, hfM⟩, hxf⟩
  haveI hLM : Scheme.Modules.IsInvertible (L ⊗ M) := hL.tensor hM
  haveI : ∀ r : s, IsLocalizedModule.Away r.1 (restrictToBasicOpen L (U : X.Opens) r.1) := fun r =>
    isLocalizedModule_restrictToBasicOpen L U r.1 hL U.2
  haveI : ∀ r : s, IsLocalizedModule.Away r.1 (restrictToBasicOpen M (U : X.Opens) r.1) := fun r =>
    isLocalizedModule_restrictToBasicOpen M U r.1 hM U.2
  haveI : ∀ r : s, IsLocalizedModule.Away r.1 (restrictToBasicOpen (L ⊗ M) (U : X.Opens) r.1) := fun r =>
    isLocalizedModule_restrictToBasicOpen (L ⊗ M) U r.1 hLM U.2
  refine bijective_of_isLocalized_span s hspan
    (fun r : s => Γ(L, X.basicOpen r.1) ⊗[Γ(X, U)] Γ(M, X.basicOpen r.1))
    (fun r : s => TensorProduct.map (restrictToBasicOpen L (U : X.Opens) r.1) (restrictToBasicOpen M (U : X.Opens) r.1))
    (fun r : s => Γ(L ⊗ M, X.basicOpen r.1))
    (fun r : s => restrictToBasicOpen (L ⊗ M) (U : X.Opens) r.1)
    (theta L M U) fun r => ?_

  have hmap : IsLocalizedModule.map (Submonoid.powers r.1)
      (TensorProduct.map (restrictToBasicOpen L (U : X.Opens) r.1) (restrictToBasicOpen M (U : X.Opens) r.1))
      (restrictToBasicOpen (L ⊗ M) (U : X.Opens) r.1) (theta L M U) = tensorBasicOpenMap L M U r.1 := by
    apply IsLocalizedModule.linearMap_ext (Submonoid.powers r.1)
      (TensorProduct.map (restrictToBasicOpen L (U : X.Opens) r.1) (restrictToBasicOpen M (U : X.Opens) r.1))
      (f' := restrictToBasicOpen (L ⊗ M) (U : X.Opens) r.1)
    rw [IsLocalizedModule.map_comp, tensorBasicOpenMap_comp_map]
  rw [hmap]
  obtain ⟨⟨sL, hsL⟩, ⟨sM, hsM⟩⟩ := r.2
  exact tensorBasicOpenMap_bijective_of L M U r.1 U.2 (theta_bijective_of_isFrameOn hsL hsM)

end Global

end InvertibleTensorSections
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_bijective_lift_tensorSectionsBilin.InvertibleTensorSections"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_bijective_lift_tensorSectionsBilin.InvertibleTensorSections"

open InvertibleTensorSections in
theorem solution
    {X : Scheme.{u}} {L M : X.Modules} (hL : Scheme.Modules.IsInvertible L) (hM : Scheme.Modules.IsInvertible M)
    (U : X.affineOpens) :
    Function.Bijective (TensorProduct.lift (Scheme.Modules.tensorSectionsBilin L M U) :
      Γ(L, U) ⊗[Γ(X, U)] Γ(M, U) →ₗ[Γ(X, U)] Γ(L ⊗ M, U)) :=
  InvertibleTensorSections.main hL hM U
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_bijective_lift_tensorSectionsBilin
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA
attribute [-instance] TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TensorProduct

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.bijective_lift_tensorSectionsBilin
    {X : Scheme.{u}} {L M : X.Modules} (hL : Scheme.Modules.IsInvertible L)
    (hM : Scheme.Modules.IsInvertible M) (U : X.affineOpens) :
    Function.Bijective (TensorProduct.lift (Scheme.Modules.tensorSectionsBilin L M U) :
      Γ(L, U) ⊗[Γ(X, U)] Γ(M, U) →ₗ[Γ(X, U)] Γ(L ⊗ M, U)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_bijective_lift_tensorSectionsBilin.solution
end
