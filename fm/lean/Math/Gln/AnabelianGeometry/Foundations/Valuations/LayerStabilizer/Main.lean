import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.LayerStabilizer.Assembly
import Gln.AnabelianGeometry.Foundations.Valuations.LayerStabilizer.PositiveGenusLayer
import Gln.AnabelianGeometry.Foundations.Valuations.LayerStabilizer.ResidueCongruence
import Gln.AnabelianGeometry.Foundations.Valuations.LayerStabilizer.Order
import Gln.AnabelianGeometry.Foundations.Curves.GenusMonotone.ReductionBelow
import Gln.AnabelianGeometry.Foundations.Curves.ReductionGenusBound.Main

noncomputable section

namespace PadicSections
namespace G

open B

theorem grdOne2StabFRest_of (hA0 : UnramifiedKernelOpenIndex) (hR1 : DecompositionImageCardLe) (hGood : LayerReductionIsGood) :
    StableRingGoodOnFiniteLayers :=
  grdOne2StabF_of (grdOne2StabFTriv_of grdOne2StabFRes_holds) (grdOne2StabFCnt_of hA0)
    grdOne2StabFUp_holds (grdOne2StabFFun_of hGood) reduction_descends_to_sublayer hR1 GrdOne2D2_holds

end G
end PadicSections
