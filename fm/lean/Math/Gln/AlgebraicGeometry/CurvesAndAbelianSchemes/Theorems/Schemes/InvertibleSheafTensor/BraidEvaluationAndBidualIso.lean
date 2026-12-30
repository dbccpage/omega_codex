import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.PresheafInternalHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.CategoryTheory.PresheavesOfModules.LocalIsomorphismsMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.Monoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.ExistsInverse
section
namespace FermatProofs.S_CategoryTheory_MonoidalClosed_isIso_ev_app_and_isIso_curry_braiding_ev_of_tensor_iso_unit

set_option autoImplicit false

universe v u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory"

namespace ReflSol

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

set_option backward.defeqAttrib.useBackward true in
noncomputable def tensorLeftEquiv {M N : C} (e : M ⊗ N ≅ 𝟙_ C) : C ≌ C :=
  CategoryTheory.Equivalence.mk (tensorLeft M) (tensorLeft N)
    (NatIso.ofComponents
      (fun X => (λ_ X).symm ≪≫ (whiskerRightIso ((β_ N M) ≪≫ e).symm X) ≪≫ α_ N M X)
      (by
        intro X Y f
        dsimp
        simp only [Category.assoc]
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right]))
    (NatIso.ofComponents
      (fun X => (α_ M N X).symm ≪≫ whiskerRightIso e X ≪≫ λ_ X)
      (by
        intro X Y f
        dsimp
        simp only [Category.assoc]
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]))

set_option backward.defeqAttrib.useBackward true in
noncomputable def tensorRightEquiv {M N : C} (e : M ⊗ N ≅ 𝟙_ C) : C ≌ C :=
  CategoryTheory.Equivalence.mk (tensorRight N) (tensorRight M)
    (NatIso.ofComponents
      (fun X => (ρ_ X).symm ≪≫ (whiskerLeftIso X ((β_ N M) ≪≫ e).symm) ≪≫ (α_ X N M).symm)
      (by
        intro X Y f
        dsimp
        simp only [Category.assoc]
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]))
    (NatIso.ofComponents
      (fun X => α_ X M N ≪≫ whiskerLeftIso X e ≪≫ ρ_ X)
      (by
        intro X Y f
        dsimp
        simp only [Category.assoc]
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]))

noncomputable def tensorLeftAdj {M N : C} (e : M ⊗ N ≅ 𝟙_ C) : tensorLeft M ⊣ tensorLeft N :=
  (tensorLeftEquiv e).toAdjunction

theorem isIso_tensorLeftAdj_counit_app {M N : C} (e : M ⊗ N ≅ 𝟙_ C) (X : C) :
    IsIso ((tensorLeftAdj e).counit.app X) := by
  change IsIso ((tensorLeftEquiv e).counitIso.hom.app X)
  infer_instance

noncomputable def tensorRightFullyFaithful {M N : C} (e : M ⊗ N ≅ 𝟙_ C) : (tensorRight N).FullyFaithful :=
  (tensorRightEquiv e).fullyFaithfulFunctor

variable [MonoidalClosed C]

theorem isIso_ev_app {M N : C} (e : M ⊗ N ≅ 𝟙_ C) (X : C) : IsIso ((ihom.ev M).app X) := by
  have h := Adjunction.rightAdjointUniq_hom_app_counit (ihom.adjunction M) (tensorLeftAdj e) X

  have h' : (ihom.ev M).app X =
      (tensorLeft M).map (((ihom.adjunction M).rightAdjointUniq (tensorLeftAdj e)).hom.app X) ≫
        (tensorLeftAdj e).counit.app X := by
    rw [h]; rfl
  rw [h']
  haveI h1 : IsIso (((ihom.adjunction M).rightAdjointUniq (tensorLeftAdj e)).hom.app X) := inferInstance
  have h2 : IsIso ((tensorLeft M).map (((ihom.adjunction M).rightAdjointUniq (tensorLeftAdj e)).hom.app X)) :=
    Functor.map_isIso _ _
  exact IsIso.comp_isIso' h2 (isIso_tensorLeftAdj_counit_app e X)

theorem isIso_toBidual {M N : C} (e : M ⊗ N ≅ 𝟙_ C) :
    IsIso (MonoidalClosed.curry ((β_ ((ihom M).obj (𝟙_ C)) M).hom ≫ (ihom.ev M).app (𝟙_ C))) := by

  let e' : M ⊗ (ihom M).obj (𝟙_ C) ≅ 𝟙_ C := @asIso _ _ _ _ ((ihom.ev M).app (𝟙_ C)) (isIso_ev_app e (𝟙_ C))
  have he' : e'.hom = (ihom.ev M).app (𝟙_ C) := rfl
  apply isIso_of_yoneda_map_bijective
  intro T
  have key : ∀ g : T ⟶ M,
      MonoidalClosed.uncurry (g ≫ MonoidalClosed.curry ((β_ ((ihom M).obj (𝟙_ C)) M).hom ≫ (ihom.ev M).app (𝟙_ C)))
        = (β_ ((ihom M).obj (𝟙_ C)) T).hom ≫ ((g ▷ (ihom M).obj (𝟙_ C)) ≫ e'.hom) := by
    intro g
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, he',
      BraidedCategory.braiding_naturality_right_assoc]
  let Φ : (T ⟶ M) ≃ ((ihom M).obj (𝟙_ C) ⊗ T ⟶ 𝟙_ C) :=
    ((tensorRightFullyFaithful e').homEquiv.trans (Iso.homCongr (Iso.refl _) e')).trans
      (Iso.homCongr (β_ ((ihom M).obj (𝟙_ C)) T).symm (Iso.refl _))
  have hΦ : ∀ g : T ⟶ M, Φ g = MonoidalClosed.uncurry
      (g ≫ MonoidalClosed.curry ((β_ ((ihom M).obj (𝟙_ C)) M).hom ≫ (ihom.ev M).app (𝟙_ C))) := by
    intro g
    rw [key]
    simp [Φ, Iso.homCongr, Functor.FullyFaithful.homEquiv]
  have hfun : (fun g : T ⟶ M =>
        g ≫ MonoidalClosed.curry ((β_ ((ihom M).obj (𝟙_ C)) M).hom ≫ (ihom.ev M).app (𝟙_ C)))
      = fun g => MonoidalClosed.curry (Φ g) := by
    funext g
    exact ((MonoidalClosed.curry_eq_iff _ _).mpr (hΦ g)).symm
  rw [hfun]
  exact (Φ.trans ⟨MonoidalClosed.curry, MonoidalClosed.uncurry, MonoidalClosed.uncurry_curry,
    MonoidalClosed.curry_uncurry⟩).bijective

end ReflSol

theorem solution
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]
    {M N : C} (e : M ⊗ N ≅ 𝟙_ C) :
    (∀ X : C, IsIso ((ihom.ev M).app X)) ∧
      IsIso (MonoidalClosed.curry
        ((β_ ((ihom M).obj (𝟙_ C)) M).hom ≫ (ihom.ev M).app (𝟙_ C))) :=
  ⟨ReflSol.isIso_ev_app e, ReflSol.isIso_toBidual e⟩
end S_CategoryTheory_MonoidalClosed_isIso_ev_app_and_isIso_curry_braiding_ev_of_tensor_iso_unit
end FermatProofs
end
section

set_option autoImplicit false

universe v u

open CategoryTheory MonoidalCategory

theorem CategoryTheory.MonoidalClosed.isIso_ev_app_and_isIso_curry_braiding_ev_of_tensor_iso_unit
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]
    {M N : C} (e : M ⊗ N ≅ 𝟙_ C) :
    (∀ X : C, IsIso ((ihom.ev M).app X)) ∧
      IsIso (MonoidalClosed.curry
        ((β_ ((ihom M).obj (𝟙_ C)) M).hom ≫ (ihom.ev M).app (𝟙_ C))) := by p2m_exact_reverting @_root_.FermatProofs.S_CategoryTheory_MonoidalClosed_isIso_ev_app_and_isIso_curry_braiding_ev_of_tensor_iso_unit.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_ev_app_and_isIso_curry_braiding_ev
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry"

theorem solution
    {X : Scheme.{u}} {L : X.Modules} (hL : Scheme.Modules.IsInvertible L) :
    (∀ F : X.Modules, IsIso ((ihom.ev L).app F)) ∧
      IsIso (MonoidalClosed.curry
        ((β_ (Scheme.Modules.dual L) L).hom ≫ (ihom.ev L).app (𝟙_ X.Modules))) := by
  obtain ⟨N, -, ⟨e⟩⟩ := hL.exists_tensor_inverse
  exact CategoryTheory.MonoidalClosed.isIso_ev_app_and_isIso_curry_braiding_ev_of_tensor_iso_unit e
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_ev_app_and_isIso_curry_braiding_ev
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.isIso_ev_app_and_isIso_curry_braiding_ev
    {X : Scheme.{u}} {L : X.Modules} (hL : Scheme.Modules.IsInvertible L) :
    (∀ F : X.Modules, IsIso ((ihom.ev L).app F)) ∧
      IsIso (MonoidalClosed.curry
        ((β_ (Scheme.Modules.dual L) L).hom ≫ (ihom.ev L).app (𝟙_ X.Modules))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_ev_app_and_isIso_curry_braiding_ev.solution
end
