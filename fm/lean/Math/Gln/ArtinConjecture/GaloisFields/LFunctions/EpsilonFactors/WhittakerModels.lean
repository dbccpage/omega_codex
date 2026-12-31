import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ContinuityPieces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Genericity.TwistedCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Duality.SelfDual
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.EpsilonContinuityPieces.genericOfNonzeroWhittaker_holds : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonContinuityPieces.GenericOfNonzeroWhittaker := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.EpsilonContinuityPieces.GenericOfNonzeroWhittaker
  intro x n τ ψ hc h1 hW ψ' hc' h1'
  obtain ⟨a, ha, rfl⟩ := ArtinGalois.F3G.selfDual_holds x ψ ψ' hc h1 hc' h1'
  exact ArtinGalois.F3G.genTwist_holds x n τ ψ a ha hW
