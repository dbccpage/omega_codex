import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.ConclusionPart03
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.PW
def SecondEstimateOfBridge : Prop := A4q → SecondEstimateOfMajorant
def RankinSelbergAssemblyReduced : Prop := RankStarCountOfInput → ContinuationOfExponentData → FirstEstimateOfUniformBridge → SecondEstimateOfBridge → MajorantOfRankinSelberg → FirstPartOfContinuation → SecondPartOfFirstPart → BrumleyBoundOfUniformComparison → UniformLocalLanglandsBridge → RankinSelbergPolynomialGrowth → FiniteRankinSelbergComparison → ArtinGalois.AsaiFamilyMasses.SatakeBoundAndDual →
  MSd → SatakeExponentBelowHalf → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehBound → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br →
  ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ArtinGalois.PW.A4true
end ArtinGalois.PW
