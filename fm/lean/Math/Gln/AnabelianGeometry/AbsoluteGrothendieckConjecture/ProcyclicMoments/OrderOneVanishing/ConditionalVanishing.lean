import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.OrderOneVanishing.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.PushforwardInvariance

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.S
open AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem s_main_of (hSC : LocalConstruction p) : S_Cut p :=
  s_of (AbsoluteGrothendieck.ScaledProcyclicMoments.W.inv_cut (p := p)) hSC

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.S
