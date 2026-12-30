import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinMonomial.FromInducedFamilies
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalStatements.ArtinMonomial
set_option autoImplicit false

theorem ArtinGalois.ConditionalReductions.artinMonomialReduction_holds : ArtinGalois.ConditionalReductions.ArtinMonomialReduction :=
  fun h => ArtinGaloisProofs.ArtinFiniteLevels.artinMonomialReduction_of fun _ _ => h
