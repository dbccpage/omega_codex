import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part27
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part26

namespace ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.F
theorem discs_statement_holds : ResidueDiscLemma := by first | exact residueDiscLemma_of s0_holds | exact classUpToUnit_holds
theorem y_A1 : A1 := a1_of s0_holds discs_statement_holds (a0_of s0_holds discs_statement_holds)
theorem y_A3 : A3 := a3_of discs_statement_holds y_A1
theorem y_A4 : A4 := a4_of s0_holds y_ET discs_statement_holds y_A1 y_A3
theorem y_D1 : D1 := d1_of s0_holds
theorem y_A5 : A5 := a5_of s0_holds kummerNormalForm_holds y_ST y_A1 y_A3 y_A4 y_D1 (d3_of s0_holds kummerNormalForm_holds y_ST discs_statement_holds y_A1 y_A4 y_D1) logarithmicFormsLemma_holds
theorem fr_head : TowerFrameLemma := fr_of y_A5 a6_holds
end ProPGrothendieck.CurveTowers.G
