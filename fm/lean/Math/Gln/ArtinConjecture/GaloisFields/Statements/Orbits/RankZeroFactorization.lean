import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.IdentityOrbitFactorization
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.SystemExistencePieces
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardLocalDatum
set_option autoImplicit false
namespace ArtinGalois.AutomorphicHeckeAnalysis.Fg
def FactorisationOfLocalConjugation : Prop := FactGen → ConjLoc → ArtinGalois.AutomorphicHeckeAnalysis.Sx.GlobalFactorisationClaim
def YAm : Prop := ConjLoc → ArchFac ∧ AntiInvariantAdelicFubini
def YFg : Prop := ArchFac → AntiInvariantAdelicFubini → Cayley → Supp → FactGen ∧ ConjLoc
def LocalOrbitsOfFactorisation : Prop := FactGen → ArtinGalois.AutomorphicHeckeAnalysis.L9.StandardDatumLocalOrbitsOfConvergence
end ArtinGalois.AutomorphicHeckeAnalysis.Fg
