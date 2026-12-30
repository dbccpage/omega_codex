import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.ResidualData
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.UniversalDeformation
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.FirstOrderDeformations
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.TaylorWilesSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.FromGaloisCohomology
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.MainTheorem
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.IharaAvoidance
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.IharaAvoidance02
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.AutomorphyCongruence
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.ChangeOfLevel
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.UnipotentMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.RootsOfUnityModEll
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PairOfSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.TypeAndCoefficientField
section

namespace RankTwoModularityLifting
theorem LI.patchMain : LI.GaloisPatchingTheorem₂ :=
  LI.patch _root_.PolarisedDeformation.GreenbergWilesCohomology.greenberg_wiles_inequality LI.D.univ LI.D.pts LI.D.tWb LI.D.frm LI.D.adEx LI.D.taylorWilesData_exist
    (LI.D.gen _root_.PolarisedDeformation.D.schur LI.D.tWb LI.D.adEx)
theorem LR.A.taylorWiles_systems_exist : LR.T.TaylorWilesSystemsExist₃ :=
  LR.taylorWilesSystems_exist _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds _root_.TameTaylorWilesSystems.T.localisationIdempotentBaseChange₂ _root_.TameTaylorWilesSystems.h1 _root_.TameTaylorWilesSystems.h2 _root_.TameTaylorWilesSystems.tW _root_.TameTaylorWilesSystems.T.rc
    _root_.PolarisedDeformation.D.hMext
end RankTwoModularityLifting
end
section

namespace RankTwoModularityLifting
theorem liftMain : IwahoriLevelLifting₂ :=
  lift_of (core LI.patchMain iA2) automorphicForms_complex_to_adic (pair_of_taylorWiles_systems LR.A.taylorWiles_systems_exist up ty0 (g4 up root nil) nil) root nil
end RankTwoModularityLifting
end
