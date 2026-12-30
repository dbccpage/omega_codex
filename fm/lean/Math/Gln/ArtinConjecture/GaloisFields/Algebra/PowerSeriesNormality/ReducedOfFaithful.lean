import Mathlib
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open scoped TensorProduct
namespace ArtinGaloisProofs.TensorPowerSeriesReduced

theorem reduced_of_faithful (A B T : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [FaithfulSMul A B] [Module.Flat A B] [CharZero A]
    [CommRing T] [IsDomain T] [Algebra A T] [Module.Finite A T] [FaithfulSMul A T] :
    IsReduced (T ⊗[A] B) := by
  classical
  letI : Algebra (FractionRing A) (FractionRing T) := FractionRing.liftAlgebra A (FractionRing T)
  letI : Algebra (FractionRing A) (FractionRing B) := FractionRing.liftAlgebra A (FractionRing B)
  haveI : IsScalarTower A (FractionRing A) (FractionRing T) :=
    FractionRing.isScalarTower_liftAlgebra A (FractionRing T)
  haveI : IsScalarTower A (FractionRing A) (FractionRing B) :=
    FractionRing.isScalarTower_liftAlgebra A (FractionRing B)
  set L := FractionRing A
  set K := FractionRing T
  set E := FractionRing B
  have h1 : Function.Injective (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A T K)
      (AlgHom.id A B)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := B)
      (IsScalarTower.toAlgHom A T K).toLinearMap (IsFractionRing.injective T K)
  haveI : Module.Flat A K :=
    (Module.flat_iff_of_isLocalization L (nonZeroDivisors A) K).mp inferInstance
  have h2 : Function.Injective (Algebra.TensorProduct.map (AlgHom.id A K)
      (IsScalarTower.toAlgHom A B E)) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := K)
      (IsScalarTower.toAlgHom A B E).toLinearMap (IsFractionRing.injective B E)
  let e3 : K ⊗[L] E ≃ₐ[L] K ⊗[A] E := IsLocalization.algebraTensorEquiv (nonZeroDivisors A) L K E
  haveI : Algebra.IsIntegral A T := inferInstance
  haveI : Algebra.IsAlgebraic L K := isAlgebraic_of_isFractionRing A T L K
  haveI : Algebra.IsSeparable L K := inferInstance
  haveI : Algebra.FormallyUnramified L K := Algebra.FormallyUnramified.of_isSeparable L K
  haveI : Algebra.EssFiniteType A K := inferInstance
  haveI : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp A L K
  haveI : Algebra.EssFiniteType E (E ⊗[L] K) := Algebra.EssFiniteType.baseChange L K E
  haveI : Algebra.FormallyUnramified E (E ⊗[L] K) := Algebra.FormallyUnramified.base_change E
  haveI : IsReduced (E ⊗[L] K) := Algebra.FormallyUnramified.isReduced_of_field E (E ⊗[L] K)
  haveI : IsReduced (K ⊗[L] E) :=
    isReduced_of_injective (Algebra.TensorProduct.comm L K E).toRingHom
      (Algebra.TensorProduct.comm L K E).injective
  haveI : IsReduced (K ⊗[A] E) :=
    isReduced_of_injective e3.symm.toRingHom e3.symm.injective
  haveI : IsReduced (K ⊗[A] B) :=
    isReduced_of_injective (Algebra.TensorProduct.map (AlgHom.id A K)
      (IsScalarTower.toAlgHom A B E)).toRingHom h2
  exact isReduced_of_injective (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A T K)
      (AlgHom.id A B)).toRingHom h1

end ArtinGaloisProofs.TensorPowerSeriesReduced
