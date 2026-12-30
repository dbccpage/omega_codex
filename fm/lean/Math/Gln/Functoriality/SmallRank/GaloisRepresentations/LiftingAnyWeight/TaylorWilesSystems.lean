import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.TaylorWilesPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.ResidualMain
namespace AutomorphyLifting.X
theorem sysTx : TaylorWilesSystemWithOrigin :=
  AutomorphyLifting.X.TaylorWilesPointsOccurrence.taylorWilesSystemWithOrigin_of _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds _root_.TameTaylorWilesSystems.T.localisationIdempotentBaseChange₂ _root_.TameTaylorWilesSystems.h1 _root_.TameTaylorWilesSystems.h2 _root_.TameTaylorWilesSystems.tW _root_.TameTaylorWilesSystems.T.rc
    _root_.PolarisedDeformation.D.hMext fun c d => AutomorphyLifting.X.TaylorWilesPointsOccurrence.taylorWilesLevelSystemExt_of (AutomorphyLifting.E.LR.ResidualHeckeModules.ResidualTaylorWilesLevelData.taylorWilesForPiece_holds₂ c d) (AutomorphyLifting.E.LR.ResidualHeckeModules.ResidualTaylorWilesLevelData.tauEx c d)
      (AutomorphyLifting.E.LR.ResidualHeckeModules.ResidualTaylorWilesLevelData.qLoc c d (AutomorphyLifting.E.LR.ResidualHeckeModules.ResidualTaylorWilesLevelData.trsBij c d))
end AutomorphyLifting.X
