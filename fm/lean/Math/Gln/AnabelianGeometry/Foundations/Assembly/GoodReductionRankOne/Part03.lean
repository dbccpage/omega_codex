import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReductionRankOne.Part02
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.OpenSubgroup

noncomputable section

namespace PadicSections
namespace G

theorem grdOne2N0_holds : UnramifiedLayerFinite := grdOne2N0_of unramifiedKernelIsOpen_holds

theorem goodRingBelowUnramifiedLayer_holds : GoodRingBelowUnramifiedLayer := goodRingBelowUnramifiedLayer_of_isOpen unramifiedKernelIsOpen_holds

theorem of_open5 (hSt : StableRingGoodOnFiniteLayers) (hUn : ExistsRingGoodOnPositiveGenusLayers)
    (hurwitzStatement : UnramifiedLayerHurwitz) (hAbv : GoodRingsAboveInUnramifiedLayer) (hR4 : GoodReductionGeneraSumEq)
    (ha1 : ResidueFieldLeReducedTower) (hb : ReducedGroupSurjection) (hc : ReducedSurjectionCuspGroups) (ha3 : ReducedSurjectionHasInverse) :
    RankOneGoodReductionOfPicTorsion :=
  of_open4 hSt hUn unramifiedKernelIsOpen_holds hurwitzStatement hAbv hR4 ha1 hb hc ha3

end G
end PadicSections
