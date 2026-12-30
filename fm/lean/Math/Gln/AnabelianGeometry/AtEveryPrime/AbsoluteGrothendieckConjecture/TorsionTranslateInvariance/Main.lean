import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.Main


namespace AbsoluteGrothendieck.W72
open AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem classes_torsionTranslate_invariant_atEveryPrime : U_Top_atEveryPrime p := fun hE hM hO hS h0 hg hB hF hI =>
  U.u_main_atEveryPrime p hE hM hO hS h0 hg hB hF (splitting_comparison_near_points p hF hI) (TorsionTranslation.tau_main p hF)

end AbsoluteGrothendieck.W72
