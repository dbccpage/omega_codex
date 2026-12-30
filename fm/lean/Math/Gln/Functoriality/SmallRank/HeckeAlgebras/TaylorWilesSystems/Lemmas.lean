import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.GroupRingLocal
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.SplitFrobeniusDensity

namespace TameTaylorWilesSystems.TaylorWilesLevels
theorem lift : Lift := TameTaylorWilesSystems.CommonEigenvectors.lift
theorem splitDense : SplitDense := TameTaylorWilesSystems.CommonEigenvectors.splitDense
theorem jointTri : JointTri := TameTaylorWilesSystems.CommonEigenvectors.jointTri
theorem hkS : HkS := TameTaylorWilesSystems.CommonEigenvectors.hkS
theorem hkC : HkC := TameTaylorWilesSystems.CommonEigenvectors.hkC
theorem groupRingCompleteLocal_restated : GroupRingCompleteLocal := TameTaylorWilesSystems.CommonEigenvectors.groupRingCompleteLocal_holds
end TameTaylorWilesSystems.TaylorWilesLevels
