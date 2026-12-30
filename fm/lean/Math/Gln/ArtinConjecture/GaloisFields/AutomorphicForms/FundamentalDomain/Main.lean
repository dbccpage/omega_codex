import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.DifferentialForms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FundamentalDomain.GammaIntegral
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FundamentalDomain.Independence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FundamentalDomain.CompactSupport
set_option autoImplicit false
open ArtinGalois.Z

theorem ArtinGalois.Z.fundamentalDomainOfQuotient_holds : ArtinGalois.Z.FundamentalDomainOfQuotient := by
  unfold ArtinGalois.Z.FundamentalDomainOfQuotient ArtinGalois.Z.FDc ArtinGalois.Z.ForallSetups
  intro hS0 _ K _ _ N X
  exact ⟨fun dual n η hη => ArtinGaloisProofs.PosDefFormDomain.part1 X (hS0 K N X).1 η hη,
    fun D D' F hD hD' hF hinv => ArtinGaloisProofs.PosDefFormDomain.part2 X hD hD' F hF hinv⟩

theorem ArtinGalois.Z.gamInt_holds : ArtinGalois.Z.GamInt := ArtinGaloisProofs.PosDefFormDomain.gammaIntegral_holds
