import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part21.Main.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part40
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part03

namespace ProPGrothendieck.MotivicMarkedExtensions
theorem curveWeights_holds : W.WeightsFromCompletedLayers := W.WK_of_VT (W.VT_of_TT_OU W.tt_holds W.towerQuotientOffBranchPoints_holds)
theorem secondWeightStatement_holds : SecondWeightStatement := W.weight_statement_of_weightsFromCompletedLayers curveWeights_holds
theorem n2_zero : N2 0 := three_statements_at_zero.2.2 secondWeightStatement_holds
theorem n3_zero : N3 0 := n3_of W.auxiliary_lemma_holds₂ n2_zero
theorem puncturedLineSectionCriterion_holds : PuncturedLineSectionCriterion := puncturedLineSectionCriterion_of_case_zero n2_zero
end ProPGrothendieck.MotivicMarkedExtensions
