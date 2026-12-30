import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.HypothesesFromConverse
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.LocalEquivalence

namespace AbsoluteGrothendieck.LocalLinesDensityOne
variable (p : ℕ) [Fact p.Prime]

theorem proPCurveIsomorphisms_in_holds : ProPCurveIsomorphisms.In p := ProPCurveIsomorphisms.hypotheses_of_localTheoremConverse p (CurveSurfaceGroup.localTheoremConverse_holds₄ p)
theorem localTheoremOpenSubgroup_holds : W83.LocalTheoremOpenSubgroup p := W83.localTheoremOpenSubgroup_of_towerHasBranchPoint p (W82.towerHasBranchPoint_holds₂ p)
theorem descentTheorem_holds₆ : ProPCurveIsomorphisms.DescentTheorem p := ProPCurveIsomorphisms.descentTheorem_deduced (proPCurveIsomorphisms_in_holds p)
theorem w88_Plc : ProPCurveIsomorphisms.Plc_Cut p := ProPCurveIsomorphisms.place_stabilisers_deduced (proPCurveIsomorphisms_in_holds p)
theorem towerProperty_holds₆ : ProPCurveIsomorphisms.TowerProperty p := ProPCurveIsomorphisms.towerProperty_deduced (proPCurveIsomorphisms_in_holds p)
theorem w88_Inj : Inj_Cut p := W83.differentialInjective_holds p

end AbsoluteGrothendieck.LocalLinesDensityOne
