import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.TwistedInvolution
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.Main
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.LeviDoubleCosets
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.MiddleLattice
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.ParahoricCells
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.CharacterExtension
namespace UnitarySimilitudeShimura
theorem parahoricToSphericalLevel' : ParahoricToSphericalLevelPos := ParahoricTrace₂.glue stSoft ParahoricTrace₂.l1 ParahoricTrace₂.l2' (ParahoricTrace₂.l3' ParahoricTrace₂.l1)
theorem galoisRepWeightZeroUnitary_of_shimuraVariety₂ (hc : HasCoh) (hs : ShVar) : GaloisRepWeightZeroUnitary := galoisRepWeightZeroUnitary_of_parahoricToSpherical parahoricToSphericalLevel' (eExt stSoft) hc hs
end UnitarySimilitudeShimura
