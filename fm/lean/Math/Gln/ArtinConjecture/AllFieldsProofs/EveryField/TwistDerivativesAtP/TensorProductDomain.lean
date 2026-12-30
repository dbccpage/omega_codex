import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.KuriharaDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.GeometricallyIntegral
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.FiniteExtensionTensorDomain
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.KuranishiAtP
open TensorProduct ArtinAllFields.EF.MC ArtinAllFields.EF.LocalAtP

theorem isDomain_W {O : Type} [CommRing O] (E : Scal O) : IsDomain E.W := by
  let K := FractionRing E.Λ
  have injΛL : Function.Injective (algebraMap E.Λ (FractionRing (𝕆 E.Λ))) := by
    rw [IsScalarTower.algebraMap_eq E.Λ (𝕆 E.Λ) (FractionRing (𝕆 E.Λ)), RingHom.coe_comp]
    refine (IsFractionRing.injective _ _).comp fun u v h => ?_
    have := congrArg (𝕆.coeff 0) h
    simpa [← 𝕆.of_C, 𝕆.coeff_of] using this
  have : FaithfulSMul E.Λ (FractionRing (𝕆 E.Λ)) := (faithfulSMul_iff_algebraMap_injective _ _).2 injΛL
  let : Algebra K E.κ := FractionRing.liftAlgebra E.Λ E.κ
  let : Algebra K (FractionRing (𝕆 E.Λ)) := FractionRing.liftAlgebra E.Λ _
  have := FractionRing.isScalarTower_liftAlgebra E.Λ E.κ
  have := FractionRing.isScalarTower_liftAlgebra E.Λ (FractionRing (𝕆 E.Λ))
  have hL : ∀ a : E.Λ, algebraMap K (FractionRing (𝕆 E.Λ)) (algebraMap E.Λ K a) =
      algebraMap (𝕆 E.Λ) (FractionRing (𝕆 E.Λ)) (algebraMap E.Λ (𝕆 E.Λ) a) := fun a => by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hD : IsDomain (E.κ ⊗[K] FractionRing (𝕆 E.Λ)) :=
    isDomain_tensor_of_finite fun K' _ _ _ hK' => isDomain_tensor_finite hL hK'
  exact MulEquiv.isDomain _
    (IsLocalization.algebraTensorEquiv (nonZeroDivisors E.Λ) K E.κ (FractionRing (𝕆 E.Λ))).symm.toMulEquiv

end ArtinAllFieldsProofs.KuranishiAtP
