import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part22

namespace ProPGrothendieck.CurveTowers.S
open ProPGrothendieck.CurveTowers.G
theorem SP_holds₂ : ConstantFormsAreLeadingTerms :=
  have p2 := p2_of p1_holds
  constantFormsAreLeadingTerms_of fr_head (p0_of discs_statement_holds fr_head y_A1 y_A5 y_D1 logarithmicFormsLemma_holds) (p6_of p1_holds p2 (p5_of p1_holds p2 (p3_of p1_holds) (p4_of p1_holds)) s1_holds) (p7_of p1_holds p2) meansOverUnramifiedLayer_holds
end ProPGrothendieck.CurveTowers.S
