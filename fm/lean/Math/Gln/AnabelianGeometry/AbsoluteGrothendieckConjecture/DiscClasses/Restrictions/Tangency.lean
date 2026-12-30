import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Statement

namespace AbsoluteGrothendieck.DiscClassDeformation.NearComponentRestrictions
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0

theorem on_Tan (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.DiscClassDeformation.Tan_Cut p := by
  intro M g m G c b w hP
  exact AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf.pt_tan M hP

end AbsoluteGrothendieck.DiscClassDeformation.NearComponentRestrictions
