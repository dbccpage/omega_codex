import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPointComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPointExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslation.Main

namespace AbsoluteGrothendieck.W72
open AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem classes_torsionTranslate_invariant : U_Top p := fun hE hM hO hS h0 hg hB hF hI =>
  U.u_main p hE hM hO hS h0 hg hB hF (splitting_comparison_near_points p hF hI) (TorsionTranslation.tau_main p hF)

end AbsoluteGrothendieck.W72
