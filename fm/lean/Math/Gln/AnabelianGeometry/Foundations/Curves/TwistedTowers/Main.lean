import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.FirstHalf
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.SecondHalf

noncomputable section

namespace PadicSections.G.Mv

theorem twistedTowers_of_frobeniusTwistComposition (hMdE : MdE) (hGnB : GnB) (hDe : DerivationStatement) (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hEx2 : CurveMapExistence)
    (hTwA : FrobeniusTwistComposition₂) : TwT :=
  PadicSections.G.TwistHalves.twistedTowers_of_left_of_right PadicSections.G.TwistLeftHalf.towerTwistHalfStatement_of
    (PadicSections.G.TwistRightHalf.twistRightStatement_of_frobeniusTwistComposition hMdE hGnB hDe hDe2 hCa0 hEx2 hTwA)

end PadicSections.G.Mv
