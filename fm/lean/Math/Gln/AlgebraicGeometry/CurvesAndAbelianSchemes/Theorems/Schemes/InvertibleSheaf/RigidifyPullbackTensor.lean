import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.Rigidification
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.Dual
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.DualOfTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_rigidify_pullback_tensor_iso

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry"

def tensorMiddleExchange {V : Type*} [Category V] [MonoidalCategory V] [BraidedCategory V]
    (A B C D : V) : (A ⊗ B) ⊗ (C ⊗ D) ≅ (A ⊗ C) ⊗ (B ⊗ D) :=
  α_ A B (C ⊗ D) ≪≫ (Iso.refl A ⊗ᵢ ((α_ B C D).symm ≪≫ (β_ B C ⊗ᵢ Iso.refl D) ≪≫ α_ C B D)) ≪≫
    (α_ A C (B ⊗ D)).symm

theorem solution
    {T P : Scheme.{u}} {σ : T ⟶ P} {q : P ⟶ T} (hσq : σ ≫ q = 𝟙 T)
    {N : T.Modules} (hN : Scheme.Modules.IsInvertible N)
    {L : P.Modules} (hL : Scheme.Modules.IsInvertible L) :
    Nonempty (Scheme.Modules.rigidify σ q ((Scheme.Modules.pullback q).obj N ⊗ L) ≅
      Scheme.Modules.rigidify σ q L) := by
  have hσL : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback σ).obj L) :=
    Scheme.Modules.IsInvertible.pullback σ hL
  obtain ⟨_, ⟨pairN⟩⟩ := Scheme.Modules.IsInvertible.dual hN
  obtain ⟨dt⟩ := Scheme.Modules.IsInvertible.dual_tensor hN hσL

  let eN : (Scheme.Modules.pullback σ).obj ((Scheme.Modules.pullback q).obj N) ≅ N :=
    (Scheme.Modules.pullbackComp σ q).app N ≪≫ (Scheme.Modules.pullbackCongr hσq).app N ≪≫
      (Scheme.Modules.pullbackId (X := T)).app N

  let eD : Scheme.Modules.dual ((Scheme.Modules.pullback σ).obj
      ((Scheme.Modules.pullback q).obj N ⊗ L)) ≅
      Scheme.Modules.dual N ⊗ Scheme.Modules.dual ((Scheme.Modules.pullback σ).obj L) :=
    Scheme.Modules.dualMapIso (Scheme.Modules.pullbackTensorObjIso σ _ _ ≪≫ (eN ⊗ᵢ Iso.refl _)) ≪≫
      dt

  let eU : (Scheme.Modules.pullback q).obj N ⊗
      (Scheme.Modules.pullback q).obj (Scheme.Modules.dual N) ≅ 𝟙_ P.Modules :=
    (Scheme.Modules.pullbackTensorObjIso q N _).symm ≪≫ (Scheme.Modules.pullback q).mapIso pairN ≪≫
      Scheme.Modules.pullbackTensorUnitObjIso q
  refine ⟨?_⟩
  change ((Scheme.Modules.pullback q).obj N ⊗ L) ⊗ (Scheme.Modules.pullback q).obj _ ≅
    L ⊗ (Scheme.Modules.pullback q).obj _
  exact (Iso.refl _ ⊗ᵢ ((Scheme.Modules.pullback q).mapIso eD ≪≫
      Scheme.Modules.pullbackTensorObjIso q _ _)) ≪≫
    tensorMiddleExchange _ _ _ _ ≪≫ (eU ⊗ᵢ Iso.refl _) ≪≫ λ_ _
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_rigidify_pullback_tensor_iso
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal'
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.nonempty_rigidify_pullback_tensor_iso
    {T P : Scheme.{u}} {σ : T ⟶ P} {q : P ⟶ T} (hσq : σ ≫ q = 𝟙 T)
    {N : T.Modules} (hN : Scheme.Modules.IsInvertible N)
    {L : P.Modules} (hL : Scheme.Modules.IsInvertible L) :
    Nonempty (Scheme.Modules.rigidify σ q ((Scheme.Modules.pullback q).obj N ⊗ L) ≅
      Scheme.Modules.rigidify σ q L) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_rigidify_pullback_tensor_iso.solution
end
