import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.CuspCentralisers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.PullbackConclusion
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.OpenStabiliserGenerators

section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints
open AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers
variable (p : ℕ) [Fact p.Prime]

theorem perfectnessStatement_holds₄_atEveryPrime (h : InAtEveryPrime p) : PerfectnessStatementAtEveryPrime p := CU.perfectnessStatement_of_In_atEveryPrime p h

theorem algebraicFormsSpan_holds₁₀_atEveryPrime (h : InAtEveryPrime p) : AlgebraicFormsSpanAtEveryPrime p := CU.algebraicFormsSpan_of_In_atEveryPrime p h

theorem twistedConjugationAction_holds₇_atEveryPrime (h : InAtEveryPrime p) : TowerFormsPoints.TwistedActionFiniteOrbitEqZeroAtEveryPrime₂ p := PT.pt_Tw_atEveryPrime p h

theorem generatorsOpenStabiliser_holds₅_atEveryPrime (h : InAtEveryPrime p) : GeneratorsOpenStabiliserAtEveryPrime p := PT.pt_Gens_atEveryPrime p h

theorem hyperplanePointGivesClass_holds₅_atEveryPrime (h : InAtEveryPrime p) : HyperplanePointGivesBlockAtEveryPrime p := KY.hyperplanePointGivesClass_of_span_of_generators_atEveryPrime h (algebraicFormsSpan_holds₁₀_atEveryPrime p h) (generatorsOpenStabiliser_holds₅_atEveryPrime p h)

end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints

end
