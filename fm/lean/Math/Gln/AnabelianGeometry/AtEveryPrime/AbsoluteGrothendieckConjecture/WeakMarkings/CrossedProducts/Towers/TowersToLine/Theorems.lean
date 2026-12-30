import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.Theorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.CuspGroupCentraliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.DerivationConclusion
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.OpenStabiliserGenerators

section

namespace AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints
open AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers
variable (p : ℕ) [Fact p.Prime]

theorem perfectnessStatement_holds₂_atEveryPrime (h : InAtEveryPrime p) : PerfectnessStatementAtEveryPrime p := CU.perfectnessStatement_of_inputs_atEveryPrime p h

theorem algebraicFormsSpan_holds₈_atEveryPrime (h : InAtEveryPrime p) : AlgebraicFormsSpanAtEveryPrime p := CU.algebraicFormsSpan_of_inputs_atEveryPrime p h

theorem twistedConjugationAction_holds₅_atEveryPrime (h : InAtEveryPrime p) : TowerFormsPoints.TwistedActionFiniteOrbitEqZeroAtEveryPrime₂ p := PT.pt_Tw_atEveryPrime p h

theorem generatorsOpenStabiliser_holds₃_atEveryPrime (h : InAtEveryPrime p) : GeneratorsOpenStabiliserAtEveryPrime p := PT.pt_Gens_atEveryPrime p h

theorem hyperplanePointGivesClass_holds₃_atEveryPrime (h : InAtEveryPrime p) : HyperplanePointGivesBlockAtEveryPrime p := KY.hyperplanePointGivesClass_of_span₄_atEveryPrime h (algebraicFormsSpan_holds₈_atEveryPrime p h) (generatorsOpenStabiliser_holds₃_atEveryPrime p h)

end AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints

end
