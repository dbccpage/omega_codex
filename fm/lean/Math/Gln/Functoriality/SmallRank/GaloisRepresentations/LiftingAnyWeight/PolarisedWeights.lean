import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.InducedPair
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.TypesOverTowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.InducedWeights

noncomputable section
namespace AutomorphyLifting.X

theorem harrisFillerPairAnyWeight_of_FillW (hFl : PolarisedDeformation.K.Fl) (hSim : PolarisedDeformation.K.Sim) (hF : ExistsAuxiliaryInducedCharacter) (hA : AutomorphyLifting.T.AdequateTensorInduced) (hIm : PolarisedDeformation.H.ImUp) : HarrisFillerPairAnyWeight :=
  FillerWeightsOnCMType.harrisFillerPairAnyWeight_of_FillW_inducedPair hFl hSim hF hA hIm

theorem wtEx : WtEx := FillerWeightsOnCMType.wtEx'

theorem tyT (_hTG : _root_.TameTaylorWilesSystems.T.TameGal) (hFl : PolarisedDeformation.K.Fl) : TyT := FillerWeightsOnCMType.tyT' hFl

end AutomorphyLifting.X
