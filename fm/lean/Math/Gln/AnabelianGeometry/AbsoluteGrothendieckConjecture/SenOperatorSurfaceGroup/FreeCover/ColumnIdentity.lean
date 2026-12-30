import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.CosetRepresentatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.RelationAnnihilator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.SpecialLiftConjugates

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

variable (p : ℕ) [Fact p.Prime]

theorem col_of_cuts (hA : ColAnn_Cut p) (hL : ColLift_Cut p) : Col_Cut p :=
  col_of_eig p (eig_of_grp p (grp_of_grp2 p (columnGroupStatement_of_annihilator_of_lift p hA hL)))

theorem columnIdentity_holds : Col_Cut p :=
  col_of_cuts p (relationAnnihilator_holds p) (specialLift_conj_cyclotomic_scaling p)

end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
