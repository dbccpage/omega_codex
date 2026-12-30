import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.Unitarity
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.DualConductor
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.DualConjugateEpsilonInputs
def DualConjN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.DualConjugateEpsilonShape.DualConj
def EpsShapeN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.DualConjugateEpsilonShape.EpsShape
def DualCondN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.FamilyConductorBounds.DualCond
end ArtinGalois.DualConjugateEpsilonInputs
