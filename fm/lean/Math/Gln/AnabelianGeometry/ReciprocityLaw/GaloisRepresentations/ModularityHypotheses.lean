import Gln.Results.Clauses.IntegralRepresentations.Main
import Gln.Results.Clauses.AbelianVarieties.AbstractNumberField.Main
import Gln.Results.Clauses.AbelianVarieties.Assembly.ComparisonOfStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

theorem purity_and_riemann_hypothesis : IntegralRep.Main := IntegralRep.main

theorem weights_zero_one_iff_abelian_varieties : AbelianCuspForms.WeightsZeroOneIffAbelianVarieties :=
  (MainClauses.ArithmeticGeometry.Field.abelianVarieties.2 AbelianMotives.ClassicalResults₂.PeriodTheorem.faltings).2
    (AbelianCuspForms.twoAdic_hypothesis_of_shtuka_formulation AbelianMotives.ClassicalResults₂.MainTheorems₄.abelian_main_theorem_ell_two)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
