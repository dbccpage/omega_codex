import Gln.AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import Gln.AbcConjecture.NumberFields.Effective.IntegerVariables.Main
import Gln.AbcConjecture.NumberFields.Effective.ScaleStructure.Main
import Gln.AbcConjecture.NumberFields.Effective.Representatives.Main
import Gln.AbcConjecture.NumberFields.Effective.Fiber.Main
import Gln.AbcConjecture.NumberFields.Effective.FiltrationSteps.Laws
import Gln.AbcConjecture.NumberFields.Effective.SymmetryLemma.Main
import Gln.AbcConjecture.NumberFields.Effective.Exact.ScaleFreeLaws
import Gln.AbcConjecture.NumberFields.Effective.RulesAtOnePrime.Main

namespace AbcNumberFields.E.Scale

theorem scalePrerequisites_holds : ScalePrerequisites where
  var := varTop
  world := setupLemmas_holds
  rep := Rep.representativeLaws_holds
  repNum := Rep.repNum
  fib := Fiber.fiberLemmas
  fibNum := Fiber.fibNum
  steps :=
    let ⟨e1, e2, i1, w1, mk, mkf, m2, r1, r2, _, rest⟩ := Steps.oneIndexStepLaws_holds
    ⟨e1, e2, i1, w1, mk, mkf, m2, r1, r2, rest⟩
  spread := Spread.spreadLaws_of_setup_representativeLaws varTop setupLemmas_holds Rep.representativeLaws_holds
  exact := Exact.laws
  words := MachineQ.RulesAtPrimeProofs.wordsAdmissibleReduction_holds MachineQ.wszUp MachineQ.smallWordsAdmissible_holds MachineQ.movingWordsAdmissible_holds MachineQ.ruleSize MachineQ.RulesAtPrimeProofs.rule_word_bounds

end AbcNumberFields.E.Scale
