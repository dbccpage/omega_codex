import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.CharacterDatum
import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.HeckeCharacterSums
import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.AsaiProductBound
import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.IsobaricNiceness
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
namespace UnitaryConverseTheorem
theorem nonVan (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) (hU : UnitaryLift.UnramifiedCMComparison) (h : UnitaryLift.NonVan0) : AutomorphicTensorProduct.NonVan :=
  N.tNV I hU h N.exists_characterDatum (N.tNA hU N.avg' (N.tChr I F hU)) (N.tNB I AutomorphicTensorProduct.genericClassSegments_holds AutomorphicTensorProduct.segmentPairLFactors_holds AutomorphicTensorProduct.irreducibleProductProperties_holds)
end UnitaryConverseTheorem
