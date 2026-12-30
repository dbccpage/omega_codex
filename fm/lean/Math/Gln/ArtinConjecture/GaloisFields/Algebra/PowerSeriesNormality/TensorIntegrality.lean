import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.IntegralTrace
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.TraceInGenericBasis
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.TensorIndependence

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinGaloisProofs.PowerSeriesExtensionFlat
open TensorProduct

theorem tmul_alg {S S' T : Type} [CommRing S] [CommRing S'] [CommRing T] [Algebra S T] [Algebra S S']
    (a : S) : (algebraMap S T a) ⊗ₜ[S] (1 : S') = (1 : T) ⊗ₜ[S] (algebraMap S S' a) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem int_B {S S' T : Type} [CommRing S] [CommRing S'] [CommRing T] [Algebra S T] [Algebra S S']
    [Module.Finite S T] (x : T ⊗[S] S') :
    letI : Algebra S' (T ⊗[S] S') := Algebra.TensorProduct.rightAlgebra
    IsIntegral S' x := by
  letI : Algebra S' (T ⊗[S] S') := Algebra.TensorProduct.rightAlgebra
  haveI : IsScalarTower S S' (T ⊗[S] S') := IsScalarTower.of_algebraMap_eq fun a => by
    rw [Algebra.TensorProduct.algebraMap_apply, tmul_alg]
    rfl
  induction x using TensorProduct.induction_on with
  | zero => exact isIntegral_zero
  | tmul t a =>
    have h1 : t ⊗ₜ[S] a = (t ⊗ₜ[S] (1 : S')) * algebraMap S' (T ⊗[S] S') a := by
      show _ = (t ⊗ₜ[S] (1 : S')) * ((1 : T) ⊗ₜ[S] a)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h1]
    refine IsIntegral.mul ?_ isIntegral_algebraMap
    have ht : IsIntegral S t := Algebra.IsIntegral.isIntegral t
    have h2 : IsIntegral S (Algebra.TensorProduct.includeLeft (R := S) (S := S) (A := T) (B := S') t) := ht.map _
    exact h2.tower_top
  | add x y hx hy => exact hx.add hy

end ArtinGaloisProofs.PowerSeriesExtensionFlat
