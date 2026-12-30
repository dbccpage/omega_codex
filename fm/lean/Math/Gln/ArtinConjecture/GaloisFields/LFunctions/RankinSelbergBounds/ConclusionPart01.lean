import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.FromAbsoluteConvergence
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.PW
def RankStarCountOfInput : Prop := ArtinGalois.AsaiFamilyMasses.SatakeBoundAndDual → RankAndCountingBounds
def RankinSelbergAssemblyRankCount : Prop := RankStarCountOfInput → ContinuationOfExponentBound → RankinSelbergGrowthBounds → MajorantBound → FirstPartOfContinuation → SecondPartOfContinuation → BrumleyBoundOfContinuation → ArtinGalois.AsaiFamilyMasses.SatakeBoundAndDual → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehBound → ArtinGalois.AutomorphicAnalyticInputs.Tree →
  ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw →
  ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ArtinGalois.PW.A4true
end ArtinGalois.PW
