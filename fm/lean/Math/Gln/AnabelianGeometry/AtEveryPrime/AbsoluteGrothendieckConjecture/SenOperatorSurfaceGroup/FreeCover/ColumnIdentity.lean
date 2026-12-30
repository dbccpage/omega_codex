import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.ColumnIdentity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.SpecialLiftConjugates
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.CosetRepresentatives

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
variable (p : ℕ) [Fact p.Prime]

theorem col_of_cuts_atEveryPrime (hA : ColAnn_Cut p) (hL : ColLift_Cut_atEveryPrime p) : Col_Cut_atEveryPrime p :=
  col_of_eig_atEveryPrime p (eig_of_grp_atEveryPrime p (grp_of_grp2_atEveryPrime p (columnGroupStatement_of_annihilator_of_lift_atEveryPrime p hA hL)))

theorem columnIdentity_holds_atEveryPrime : Col_Cut_atEveryPrime p :=
  col_of_cuts_atEveryPrime p (relationAnnihilator_holds p) (specialLift_conj_cyclotomic_scaling_atEveryPrime p)

end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
