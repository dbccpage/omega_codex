import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.CuspCentralisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.FormPullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.ImageDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.PullbackConclusion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.OpenStabiliserGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.WeightOneForm

section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints
open AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers

variable (p : ℕ) [Fact p.Prime]

theorem perfectnessStatement_holds₄ (h : In p) : PerfectnessStatement p := CU.perfectnessStatement_of_In p h
theorem algebraicFormsSpan_holds₁₀ (h : In p) : AlgebraicFormsSpan p := CU.algebraicFormsSpan_of_In p h
theorem twistedConjugationAction_holds₇ (h : In p) : TowerFormsPoints.TwistedConjugationAction p := PT.pt_Tw p h
theorem generatorsOpenStabiliser_holds₅ (h : In p) : GeneratorsOpenStabiliser p := PT.pt_Gens p h
theorem hyperplanePointGivesClass_holds₅ (h : In p) : HyperplanePointGivesBlock p := KY.hyperplanePointGivesClass_of_span_of_generators h (algebraicFormsSpan_holds₁₀ p h) (generatorsOpenStabiliser_holds₅ p h)

end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints
end
