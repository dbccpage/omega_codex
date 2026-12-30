import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.HeightOneKernelStatements
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.ReducedOfFaithful
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.ElementPrimeToUniformizer
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open scoped TensorProduct
namespace ArtinGaloisProofs.TensorPowerSeriesReduced

theorem f_inj (O W : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] (f : O →+* W)
    (hf : (IsLocalRing.maximalIdeal O).map f = IsLocalRing.maximalIdeal W) :
    Function.Injective f := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra h
  have hp : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have hm : (RingHom.ker f).IsMaximal := hp.isMaximal h
  have he : RingHom.ker f = IsLocalRing.maximalIdeal O := IsLocalRing.eq_maximalIdeal hm
  apply IsDiscreteValuationRing.not_a_field W
  rw [← hf, Ideal.map_eq_bot_iff_le_ker, he]

theorem map_inj {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    (d : ℕ) : Function.Injective (MvPowerSeries.map (σ := Fin d) f) := by
  intro x y h
  ext n
  have := congrArg (MvPowerSeries.coeff n) h
  simp only [MvPowerSeries.coeff_map] at this
  exact hf this

end ArtinGaloisProofs.TensorPowerSeriesReduced

namespace ArtinGalois.FA

theorem faithfulReducedOfFlat_holds : FaithfulReducedOfFlat := by
  intro hflat O W _ _ _ _ _ _ _ _ _ _ f hf d T _ _ _ _ hker
  letI : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
  haveI : Module.Flat (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := hflat O W f hf d
  haveI : IsDomain (MvPowerSeries (Fin d) O) := NoZeroDivisors.to_isDomain _
  haveI : IsDomain (MvPowerSeries (Fin d) W) := NoZeroDivisors.to_isDomain _
  haveI : CharZero (MvPowerSeries (Fin d) O) :=
    charZero_of_injective_ringHom MvPowerSeries.C_injective
  haveI : FaithfulSMul (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (ArtinGaloisProofs.TensorPowerSeriesReduced.map_inj f (ArtinGaloisProofs.TensorPowerSeriesReduced.f_inj O W f hf) d)
  haveI : FaithfulSMul (MvPowerSeries (Fin d) O) T :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr ((RingHom.injective_iff_ker_eq_bot _).mpr hker)
  exact ArtinGaloisProofs.TensorPowerSeriesReduced.reduced_of_faithful _ _ T

theorem heightOneReducedOfCoprimeCase_holds : HeightOneReducedOfCoprimeCase := by
  intro hF hP hV O W _ _ _ _ _ _ _ _ _ _ f hf d T _ _ _ _ hh
  haveI := RingHom.ker_isPrime (algebraMap (MvPowerSeries (Fin d) O) T)
  by_cases h0 : RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T) = ⊥
  · exact hF O W f hf d T h0
  by_cases h1 : (IsLocalRing.maximalIdeal O).map (MvPowerSeries.C : O →+* MvPowerSeries (Fin d) O) ≤
      RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T)
  · exact hP O W f hf d T h1
  · exact hV O W f hf d T hh (ArtinGaloisProofs.TensorPowerSeriesReduced.exists_prime_to O d _ h0 h1)

end ArtinGalois.FA
