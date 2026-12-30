import Mathlib
import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.DerivationStatements
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.FA
open scoped TensorProduct

def PowerSeriesExtensionFlat : Prop := ∀ (O W : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] (f : O →+* W),
  (IsLocalRing.maximalIdeal O).map f = IsLocalRing.maximalIdeal W →
  ∀ (d : ℕ), letI : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
    Module.Flat (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W)

def TensorPowerSeriesReduced : Prop := ∀ (O W : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] (f : O →+* W),
  (IsLocalRing.maximalIdeal O).map f = IsLocalRing.maximalIdeal W →
  ∀ (d : ℕ) (T : Type) [CommRing T] [IsDomain T]
    [Algebra (MvPowerSeries (Fin d) O) T] [Module.Finite (MvPowerSeries (Fin d) O) T],
    letI : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
    IsReduced (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W)

def TensorPowerSeriesConductor : Prop := ∀ (O W : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] (f : O →+* W),
  (IsLocalRing.maximalIdeal O).map f = IsLocalRing.maximalIdeal W →
  ∀ (d : ℕ) (T : Type) [CommRing T] [IsDomain T] [IsIntegrallyClosed T]
    [Algebra (MvPowerSeries (Fin d) O) T] [Module.Finite (MvPowerSeries (Fin d) O) T]
    [FaithfulSMul (MvPowerSeries (Fin d) O) T],
    letI : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
    ∃ δ : MvPowerSeries (Fin d) O, δ ≠ 0 ∧ ∀ y : FractionRing (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W),
      IsIntegral (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W) y → ∃ r : (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W),
        algebraMap (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W) (FractionRing (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W)) r =
          algebraMap (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W) (FractionRing (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W)) (algebraMap (MvPowerSeries (Fin d) O) (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W) δ) * y

def HeightOneValuativeCriterion : Prop := ∀ (O W : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] (f : O →+* W),
  (IsLocalRing.maximalIdeal O).map f = IsLocalRing.maximalIdeal W →
  ∀ (d : ℕ) (T : Type) [CommRing T] [IsDomain T] [IsIntegrallyClosed T]
    [Algebra (MvPowerSeries (Fin d) O) T] [Module.Finite (MvPowerSeries (Fin d) O) T]
    [FaithfulSMul (MvPowerSeries (Fin d) O) T],
    letI : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
    ∀ δ : MvPowerSeries (Fin d) O, δ ≠ 0 → ∀ x : (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W),
      (∀ j : ℕ, x ^ (j + 1) ∈ Ideal.span {algebraMap (MvPowerSeries (Fin d) O) (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W) δ ^ j}) →
      x ∈ Ideal.span {algebraMap (MvPowerSeries (Fin d) O) (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W) δ}

def ReducedOfFlat : Prop := PowerSeriesExtensionFlat → TensorPowerSeriesReduced
def ConductorOfFlat : Prop := PowerSeriesExtensionFlat → TensorPowerSeriesConductor
def ValuativeOfFlatReduced : Prop := PowerSeriesExtensionFlat → TensorPowerSeriesReduced → HeightOneValuativeCriterion
def NormalityOfReducedConductor : Prop := PowerSeriesExtensionFlat → TensorPowerSeriesReduced → TensorPowerSeriesConductor → HeightOneValuativeCriterion → NormalDomainTensorNormal
end ArtinGalois.FA
