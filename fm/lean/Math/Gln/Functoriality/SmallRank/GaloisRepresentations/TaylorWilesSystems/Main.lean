import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.Lattices
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.Interpolation
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.MainTheorem
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.Main

namespace AutomorphyLifting
theorem LR.sysTMain : LR.T.TaylorWilesSystemExists :=
  LR.taylorWiles_systems _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds _root_.TameTaylorWilesSystems.T.localisationIdempotentBaseChange₂ _root_.TameTaylorWilesSystems.h1 _root_.TameTaylorWilesSystems.h2 _root_.TameTaylorWilesSystems.tW _root_.TameTaylorWilesSystems.T.rc
    _root_.PolarisedDeformation.D.hMext
theorem LR.congMain : LR.T.Cong := LR.congruence_of_formsFreeBaseChange₂ _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds
theorem LR.interpolation_holds : LR.T.InterpolationModPower :=
  LR.interpolationModPower_of_heckeOperatorsExtend _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds _root_.TameTaylorWilesSystems.T.localisationIdempotentBaseChange₂ _root_.TameTaylorWilesSystems.h1 _root_.TameTaylorWilesSystems.T.rc _root_.PolarisedDeformation.D.hMext
end AutomorphyLifting
