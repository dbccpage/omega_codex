import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RiemannForm
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.TensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.MonoidalLocalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.PresheafInternalHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidalBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.DualMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_mumfordBundle_tensor_iso_tensor

set_option autoImplicit false

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation"

namespace LTensor

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

def swapMiddle (X₁ X₂ Y₁ Y₂ : C) : (X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ≅ (X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂) :=
  calc (X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ≅ X₁ ⊗ (X₂ ⊗ (Y₁ ⊗ Y₂)) := α_ _ _ _
    _ ≅ X₁ ⊗ ((X₂ ⊗ Y₁) ⊗ Y₂) := whiskerLeftIso _ (α_ _ _ _).symm
    _ ≅ X₁ ⊗ ((Y₁ ⊗ X₂) ⊗ Y₂) := whiskerLeftIso _ (whiskerRightIso (β_ _ _) _)
    _ ≅ X₁ ⊗ (Y₁ ⊗ (X₂ ⊗ Y₂)) := whiskerLeftIso _ (α_ _ _ _)
    _ ≅ (X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂) := (α_ _ _ _).symm

def isoOfInv {X P Q : C} (eP : X ⊗ P ≅ 𝟙_ C) (eQ : X ⊗ Q ≅ 𝟙_ C) : P ≅ Q :=
  calc P ≅ P ⊗ 𝟙_ C := (ρ_ _).symm
    _ ≅ P ⊗ (X ⊗ Q) := whiskerLeftIso _ eQ.symm
    _ ≅ (P ⊗ X) ⊗ Q := (α_ _ _ _).symm
    _ ≅ (X ⊗ P) ⊗ Q := whiskerRightIso (β_ _ _) _
    _ ≅ 𝟙_ C ⊗ Q := whiskerRightIso eP _
    _ ≅ Q := λ_ _

def tensorInvIso {Am Bm A' B' : C} (eA : Am ⊗ A' ≅ 𝟙_ C) (eB : Bm ⊗ B' ≅ 𝟙_ C) : (Am ⊗ Bm) ⊗ (A' ⊗ B') ≅ 𝟙_ C :=
  swapMiddle Am Bm A' B' ≪≫ (eA ⊗ᵢ eB) ≪≫ λ_ _

end LTensor

open LTensor in
theorem solution
    (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (𝓜 𝓜' : A.Modules)
    (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (h𝓜' : Scheme.Modules.IsInvertible 𝓜') :
    Nonempty (mumfordBundle f L (𝓜 ⊗ 𝓜') ≅ mumfordBundle f L 𝓜 ⊗ mumfordBundle f L 𝓜') := by
  classical
  let D := Scheme.Modules.dual 𝓜
  let D' := Scheme.Modules.dual 𝓜'
  obtain ⟨hD, ⟨e𝓜⟩⟩ := h𝓜.dual_monoidalV2
  obtain ⟨hD', ⟨e𝓜'⟩⟩ := h𝓜'.dual_monoidalV2
  obtain ⟨-, ⟨eMM⟩⟩ := (h𝓜.tensor_monoidalV2 h𝓜').dual_monoidalV2

  have eDD : Scheme.Modules.dual (𝓜 ⊗ 𝓜') ≅ D ⊗ D' := isoOfInv eMM (tensorInvIso e𝓜 e𝓜')
  let Pa := Scheme.Modules.pullback (addMor f L)
  let P1 := Scheme.Modules.pullback (pullback.fst f f)
  let P2 := Scheme.Modules.pullback (pullback.snd f f)
  refine ⟨?_⟩
  calc mumfordBundle f L (𝓜 ⊗ 𝓜')
      ≅ (Pa.obj 𝓜 ⊗ Pa.obj 𝓜') ⊗ ((P1.obj D ⊗ P1.obj D') ⊗ (P2.obj D ⊗ P2.obj D')) :=
        (Scheme.Modules.pullbackTensorObjIso _ _ _) ⊗ᵢ
          ((P1.mapIso eDD ≪≫ Scheme.Modules.pullbackTensorObjIso _ _ _) ⊗ᵢ
           (P2.mapIso eDD ≪≫ Scheme.Modules.pullbackTensorObjIso _ _ _))
    _ ≅ (Pa.obj 𝓜 ⊗ Pa.obj 𝓜') ⊗ ((P1.obj D ⊗ P2.obj D) ⊗ (P1.obj D' ⊗ P2.obj D')) :=
        whiskerLeftIso _ (swapMiddle _ _ _ _)
    _ ≅ (Pa.obj 𝓜 ⊗ (P1.obj D ⊗ P2.obj D)) ⊗ (Pa.obj 𝓜' ⊗ (P1.obj D' ⊗ P2.obj D')) :=
        swapMiddle _ _ _ _
end
end S_AlgebraicGeometry_Polarisation_nonempty_mumfordBundle_tensor_iso_tensor
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.nonempty_mumfordBundle_tensor_iso_tensor
    (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (𝓜 𝓜' : A.Modules)
    (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (h𝓜' : Scheme.Modules.IsInvertible 𝓜') :
    Nonempty (mumfordBundle f L (𝓜 ⊗ 𝓜') ≅ mumfordBundle f L 𝓜 ⊗ mumfordBundle f L 𝓜') := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_mumfordBundle_tensor_iso_tensor.solution
end
