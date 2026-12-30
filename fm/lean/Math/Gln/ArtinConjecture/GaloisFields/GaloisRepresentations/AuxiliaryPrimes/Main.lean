import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.AuxiliaryPrimes
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AuxiliaryPrimes.GoodFrobenius
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data

theorem ArtinGalois.AutomorphyLiftingGlobalData.limitPrimeGoodness_holds : ArtinGalois.AutomorphyLiftingGlobalData.LimitPrimeGoodness := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.LimitPrimeGoodness
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11
  unfold ArtinGalois.AutomorphyLiftingGlobalData.Claims11
  intro g hg
  exact ⟨fun n => ⟨ArtinGaloisProofs.AuxiliaryPrimesFrobenius.cl1 d11 hg n, ArtinGaloisProofs.AuxiliaryPrimesFrobenius.cl2 d11 hg n, ArtinGaloisProofs.AuxiliaryPrimesFrobenius.cl3 d11 hg n⟩,
    ArtinGaloisProofs.AuxiliaryPrimesFrobenius.cl4 d11 hg, ArtinGaloisProofs.AuxiliaryPrimesFrobenius.cl5 d11 hg⟩
