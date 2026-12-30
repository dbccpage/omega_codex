import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.UniformExponentBound
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.PW
def FirstPartOfContinuation : Prop := ContinuationAndSummability → LogDerivLemmaFirstPart
def SecondPartOfContinuation : Prop := ContinuationAndSummability → LogDerivLemmaSecondPart
def BrumleyBoundOfContinuation : Prop := ContinuationAndSummability → BrumleyBoundImaginaryAxis
def RankinSelbergAssemblyContinuation : Prop := RankAndCountingBounds → ContinuationOfExponentBound → RankinSelbergGrowthBounds → MajorantBound → FirstPartOfContinuation → SecondPartOfContinuation → BrumleyBoundOfContinuation → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehBound → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound →
  ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat →
  ArtinGalois.PW.A4true
end ArtinGalois.PW
