import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.FiniteFunctionComparison
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.PW
def SecondPartOfFirstPart : Prop := ContinuationAndSummability → RankinSelbergGrowthBounds → LogDerivLemmaFirstPart → LogDerivLemmaSecondPart
def RankinSelbergAssemblyTwoParts : Prop := RankStarCountOfInput → ContinuationOfExponentData → FirstEstimateOfBridge → SecondEstimateOfMajorant → MajorantOfRankinSelberg → FirstPartOfContinuation → SecondPartOfFirstPart → BrumleyBoundOfComparison → A4q → RankinSelbergPolynomialGrowth → L1E → ArtinGalois.AsaiFamilyMasses.SatakeBoundAndDual → MSd →
  SatakeExponentBelowHalf → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehBound → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D →
  ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ArtinGalois.PW.A4true
end ArtinGalois.PW
