import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReductionRankOne.Part01
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.GoodRingBelow

noncomputable section

namespace PadicSections
namespace G

theorem of_open4 (hSt : StableRingGoodOnFiniteLayers) (hUn : ExistsRingGoodOnPositiveGenusLayers) (hA0o : UnramifiedKernelIsOpen)
    (hurwitzStatement : UnramifiedLayerHurwitz) (hAbv : GoodRingsAboveInUnramifiedLayer) (hR4 : GoodReductionGeneraSumEq)
    (ha1 : ResidueFieldLeReducedTower) (hb : ReducedGroupSurjection) (hc : ReducedSurjectionCuspGroups) (ha3 : ReducedSurjectionHasInverse) :
    RankOneGoodReductionOfPicTorsion :=
  of_open3 hSt hUn (grdOne2N0_of hA0o) hurwitzStatement hAbv (goodRingBelowUnramifiedLayer_of_isOpen hA0o) hR4 ha1 hb hc ha3

end G
end PadicSections
