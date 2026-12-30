import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLayers.TransferReduction
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLayers.InertiaLiftingInfinite

noncomputable section

namespace PadicSections
namespace G

theorem GrdR1Trans_holds : InertiaConditionPassesToLayer := grdR1Trans_of grdR1TransLift_holds

end G
end PadicSections
