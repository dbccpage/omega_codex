import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.Converse
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.Quotients
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.ZeroOrOne

namespace AbsoluteGrothendieck.CurveSurfaceGroup
variable (p : ℕ) [Fact p.Prime]

theorem curveGroup_weights_le_one_pass_to_quotients_atEveryPrime (hp : 2 ≤ p) : Quo_Cut p := weights_le_one_pass_to_quotients_atEveryPrime p hp

theorem weightsZeroOrOne_holds_atEveryPrime : WeightsZeroOrOneAtEveryPrime p := weights_zero_or_one_atEveryPrime p

theorem w86_B_atEveryPrime : as_B_atEveryPrime p := ⟨curveGroupExists_holds p, inertia_image_finite_pGroup_holds p, cuspCharacterValues_holds p, curveGroup_freeness_holds p, cupProductNondegenerate_holds p, markingTheorem_holds₄ p, capping_quotient_holds p, padic_cusp_character_values_holds p,
  w86_Lay, w86_Sec p, w86_Rho p, surfaceGroup_marking_holds p, w86_Inn, curveGroup_weights_le_one_pass_to_quotients_atEveryPrime p, weightsZeroOrOne_holds_atEveryPrime p⟩

theorem curveGroupMarkedType_of_coreStatement₂_atEveryPrime (h : EigensectionCountBoundAtEveryPrime p) : CurveGroupMarkedTypeAtEveryPrime p := curveGroupMarkedType_of_coreStatement_atEveryPrime (w86_B_atEveryPrime p) h

theorem homologyHodgeTateWeightsLeOne_of_coreStatement_atEveryPrime (h : EigensectionCountBoundAtEveryPrime p) : HomologyHodgeTateWeightsLeOneAtEveryPrime p := as_le_atEveryPrime (w86_B_atEveryPrime p) h

theorem localTheoremConverse_of_coreStatement_atEveryPrime (h : EigensectionCountBoundAtEveryPrime p) : CurveGroupLocalTheoremConverseAtEveryPrime p := as_conv_atEveryPrime (curveGroup_hypotheses_hold p) (w86_B_atEveryPrime p) h

end AbsoluteGrothendieck.CurveSurfaceGroup
