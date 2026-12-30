import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Results
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.Main

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem
open AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0
variable (p : ℕ) [Fact p.Prime]
variable {p} (h : ClassHypothesesAtEveryPrime p)
include h

theorem completeCurveLocalTheorem_Pt_atEveryPrime : SectionGivesBlockAtEveryPrime p := Pt.point_statement_of_classHypotheses_atEveryPrime p h

end AbsoluteGrothendieck.CompleteCurveLocalTheorem
