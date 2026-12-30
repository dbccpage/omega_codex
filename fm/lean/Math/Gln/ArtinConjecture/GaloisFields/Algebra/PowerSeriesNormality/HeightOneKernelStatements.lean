import Mathlib
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.ReducednessStatements
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.FA
open scoped TensorProduct
def TensorReducedCoprimeKernel : Prop := ∀ (O W : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] (f : O →+* W),
  (IsLocalRing.maximalIdeal O).map f = IsLocalRing.maximalIdeal W →
  ∀ (d : ℕ) (T : Type) [CommRing T] [IsDomain T]
    [Algebra (MvPowerSeries (Fin d) O) T] [Module.Finite (MvPowerSeries (Fin d) O) T],
    (RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T)).height ≤ 1 → (∃ g ∈ RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T),
      g ∉ (IsLocalRing.maximalIdeal O).map (MvPowerSeries.C : O →+* MvPowerSeries (Fin d) O)) →
    letI : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
    IsReduced (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W)

def CoprimeKernelReducedOfFaithful : Prop := TensorReducedFaithful → TensorReducedCoprimeKernel
def HeightOneReducedOfCoprimeCase : Prop := TensorReducedFaithful → TensorReducedCharP → TensorReducedCoprimeKernel → TensorReducedHeightOneKernel
end ArtinGalois.FA
