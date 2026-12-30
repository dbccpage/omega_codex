import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Assembly.Main

namespace ProPGrothendieck.MotivicMarkedExtensions
theorem rc_holds : IR.SingleIrreducibleLayer.WeightedBaseCurveCase := aux_statement_of_markedExtension_statement ProPGrothendieck.MarkedExtensions₂.L.weightsOnCurve_holds
theorem three_statements_at_zero : N0 0 ∧ N1 0 ∧ (SecondWeightStatement → N2 0) := n_all (property_at_zero AbsoluteGenusZero.z0_holds rc_holds)
end ProPGrothendieck.MotivicMarkedExtensions
