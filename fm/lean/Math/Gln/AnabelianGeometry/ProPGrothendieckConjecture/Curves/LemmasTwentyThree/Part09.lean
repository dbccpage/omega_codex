import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part47
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part01

namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.K
theorem j_x3 : X.X3 := W.x3_of CurveTowers.S.p1_holds (CurveTowers.S.p2_of CurveTowers.S.p1_holds) j_x2 W.x1_holds
theorem j_p0 : W.P0 := W.p0_of G.fr_head (A.P.b0_of A.P.discs_statement_holds) classesWithTwoPoles_holds cuspidalFrameLemma_holds (CurveTowers.S.p0_of G.discs_statement_holds G.fr_head G.y_A1 G.y_A5 G.y_D1 G.logarithmicFormsLemma_holds)
theorem j_c1 : W.C1 := W.c1_of lu_holds₂ B.h0_of
theorem passageToBoundary_holds : W.PassageToBoundary := W.passageToBoundary_of lu_holds₂ B.h0_of j_c1
theorem j_d0 : W.D0 := W.d0_of A.P.ordinaryKummerFormExists_holds (A.P.b0_of A.P.discs_statement_holds) (A.P.a0_of A.P.discs_statement_holds) lu_holds₂ classesWithTwoPoles_holds cuspidalFrameLemma_holds j_p0 A.P.discs_statement_holds passageToBoundary_holds
theorem OB_two_mul_eq_pow_add_one : W.CuspidalOrbitLemma fun p g => ∃ u, 2 * g = p ^ u + 1 := j_a j_x3 j_p0 j_c1 j_d0
end ProPGrothendieck.CurveTowers.W
