import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.GammaData
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.Comparison
import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Statement
import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.OftenGood
import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GlobalStatements
import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.SatakeShape
import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.PrimeRank
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.PAN

def BaseChangeLemmaOfInputs : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma
def SolubleReductionOfGrunwaldWang : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticPrimeRank.E2p → ArtinGalois.TwistedNonvanishingTowers₂.TowerMembersOftenGood
def GoodEnlargeN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.TwistedNonvanishingTowers₂.GoodEnlarge'
def A4trueN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D →
  ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ArtinGalois.PW.A4true
def Bridge102N : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ArtinGalois.PW.Bridge102
def OftenTrueN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ArtinGalois.AutomorphyLiftingGlobalData.FloorFin → ArtinGalois.TwistedNonvanishingTowers₂.InducedOftenGoodPrimeRank → ArtinGalois.EllipticPrimeRank.E1 →
  ArtinGalois.PW.OftenTrue
def TowerEstimatesOfParts : Prop := ArtinGalois.PW.PlAx → ArtinGalois.PW.CompactGroupMomentBounds → ArtinGalois.PW.A4true → ArtinGalois.PW.PrimeRankSupercuspidalTowerBound → ArtinGalois.PW.G1true → ArtinGalois.PW.OftenTrue →
  ArtinGalois.PW.PrimeRankTowerEstimates
def MemShapeN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.PW.MemShape
def E1N : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.EllipticPrimeRank.E1
def EllipticPrimeRankOfInputs : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.EllipticPrimeRank.E2p
def AbstractEstimatesOfTower : Prop := ArtinGalois.PW.PrimeRankTowerEstimates → ArtinGalois.PW.Export
end ArtinGalois.PAN
