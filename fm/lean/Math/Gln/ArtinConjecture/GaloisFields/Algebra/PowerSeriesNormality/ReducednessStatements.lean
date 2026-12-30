import Mathlib
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.Statements
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.FA
open scoped TensorProduct
def TensorReducedFaithful : Prop := ∀ (O W : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] (f : O →+* W),
  (IsLocalRing.maximalIdeal O).map f = IsLocalRing.maximalIdeal W →
  ∀ (d : ℕ) (T : Type) [CommRing T] [IsDomain T]
    [Algebra (MvPowerSeries (Fin d) O) T] [Module.Finite (MvPowerSeries (Fin d) O) T],
    RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T) = ⊥ →
    letI : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
    IsReduced (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W)

def TensorReducedCharP : Prop := ∀ (O W : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] (f : O →+* W),
  (IsLocalRing.maximalIdeal O).map f = IsLocalRing.maximalIdeal W →
  ∀ (d : ℕ) (T : Type) [CommRing T] [IsDomain T]
    [Algebra (MvPowerSeries (Fin d) O) T] [Module.Finite (MvPowerSeries (Fin d) O) T],
    (IsLocalRing.maximalIdeal O).map (MvPowerSeries.C : O →+* MvPowerSeries (Fin d) O) ≤ RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T) →
    letI : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
    IsReduced (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W)

def TensorReducedPrincipalKernel : Prop := ∀ (O W : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] (f : O →+* W),
  (IsLocalRing.maximalIdeal O).map f = IsLocalRing.maximalIdeal W →
  ∀ (d : ℕ) (T : Type) [CommRing T] [IsDomain T]
    [Algebra (MvPowerSeries (Fin d) O) T] [Module.Finite (MvPowerSeries (Fin d) O) T],
    (∃ g, g ≠ 0 ∧ RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T) = Ideal.span {g} ∧
      g ∉ (IsLocalRing.maximalIdeal O).map (MvPowerSeries.C : O →+* MvPowerSeries (Fin d) O)) →
    letI : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
    IsReduced (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W)

def TensorReducedHeightOneKernel : Prop := ∀ (O W : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] (f : O →+* W),
  (IsLocalRing.maximalIdeal O).map f = IsLocalRing.maximalIdeal W →
  ∀ (d : ℕ) (T : Type) [CommRing T] [IsDomain T]
    [Algebra (MvPowerSeries (Fin d) O) T] [Module.Finite (MvPowerSeries (Fin d) O) T],
    (RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T)).height ≤ 1 →
    letI : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
    IsReduced (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W)

def FaithfulReducedOfFlat : Prop := PowerSeriesExtensionFlat → TensorReducedFaithful
def CharPReducedOfFlat : Prop := PowerSeriesExtensionFlat → TensorReducedCharP
def PrincipalKernelReducedOfFaithful : Prop := TensorReducedFaithful → TensorReducedPrincipalKernel
def HeightOneReducedOfPrincipalCase : Prop := TensorReducedFaithful → TensorReducedCharP → TensorReducedPrincipalKernel → TensorReducedHeightOneKernel
def ValuativeOfFlatHeightOneReduced : Prop := PowerSeriesExtensionFlat → TensorReducedHeightOneKernel → HeightOneValuativeCriterion
def NormalityOfFaithfulReduced : Prop := PowerSeriesExtensionFlat → TensorReducedFaithful → TensorPowerSeriesConductor → HeightOneValuativeCriterion → NormalDomainTensorNormal
end ArtinGalois.FA
