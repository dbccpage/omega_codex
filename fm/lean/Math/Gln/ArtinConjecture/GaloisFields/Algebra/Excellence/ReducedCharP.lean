import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.Statement
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.FrobeniusFinitePowerSeries
set_option autoImplicit false
open IsLocalRing

theorem ArtinGalois.ReciprocityTheoremAssembly.completionReducedCharP_holds : ArtinGalois.ReciprocityTheoremAssembly.CompletionReducedCharP := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.CompletionReducedCharP ArtinGalois.ReciprocityTheoremAssembly.Red
  intro _ p _ O _ _ m R _ _ _ f hf hp 𝔭 _ _
  have hp' : (p : R) = 0 := hp
  have : CharP R p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp'
  have : IsNoetherianRing R := by
    let _ := f.toAlgebra
    have : Module.Finite (MvPowerSeries (Fin m) O) R := hf
    exact IsNoetherianRing.of_finite (MvPowerSeries (Fin m) O) R
  have : IsDomain (Localization.AtPrime 𝔭) :=
    IsLocalization.isDomain_localization 𝔭.primeCompl_le_nonZeroDivisors
  have : CharP (Localization.AtPrime 𝔭) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
      rw [← map_natCast (algebraMap R (Localization.AtPrime 𝔭)), hp', map_zero])
  exact ArtinGaloisProofs.FrobeniusFiniteRings.hat_reduced p
    (ArtinGaloisProofs.FrobeniusFiniteRings.isFrobeniusFinite_localization p (ArtinGaloisProofs.FrobeniusFiniteRings.frobeniusFinite_of_finite p O f hf hp') 𝔭) (maximalIdeal _)
