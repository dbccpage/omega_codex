import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.Rank
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.Span
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.PointClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.CuspClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.CurveSum
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.BranchPlaces
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.HyperplanePoints.Generators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.HyperplanePoints.TwistedFiniteOrbit
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.DerivationsRegularForms.FiniteExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.NonzeroMultiplier

namespace AbsoluteGrothendieck.TowerFormsPoints
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
variable (p : ℕ) [Fact p.Prime]

theorem padicPowers_holds₃_atEveryPrime : PadicPowersAtEveryPrime p := CU.padicPowers_proof_atEveryPrime

theorem genusZeroGroupCentreless_holds_atEveryPrime (h : InAtEveryPrime p) : CentraliserPropertiesAtEveryPrime p := CU.genusZeroGroupCentreless_of_in_atEveryPrime p h

theorem perfectnessStatement_holds₃_atEveryPrime (h : InAtEveryPrime p) : PerfectnessStatementAtEveryPrime p := CU.perfectnessStatement_of_in_atEveryPrime p h

theorem rankFormula_holds₂_atEveryPrime (h : InAtEveryPrime p) : RankFormulaAtEveryPrime p := CU.rankFormula_of_in_atEveryPrime p h

theorem algebraicFormsSpan_holds₉_atEveryPrime (h : InAtEveryPrime p) : AlgebraicFormsSpanAtEveryPrime p := CU.algebraicFormsSpan_of_in_atEveryPrime p h

theorem finiteSetInFiniteExtension_holds_atEveryPrime (h : InAtEveryPrime p) : FiniteSetInFiniteExtension p := DerivationsRegularForms.finiteSetInFiniteExtension_of_in_atEveryPrime p h

theorem twistedConjugationAction_holds₆_atEveryPrime (h : InAtEveryPrime p) : TowerFormsPoints.TwistedActionFiniteOrbitEqZeroAtEveryPrime₂ p := PT.pt_Tw_atEveryPrime p h

theorem generatorsOpenStabiliser_holds₄_atEveryPrime (h : InAtEveryPrime p) : GeneratorsOpenStabiliserAtEveryPrime p := PT.pt_Gens_atEveryPrime p h

theorem hyperplanePointGivesClass_holds₄_atEveryPrime (h : InAtEveryPrime p) : HyperplanePointGivesBlockAtEveryPrime p := KY.hyperplanePointGivesClass_of_span₅_atEveryPrime h (algebraicFormsSpan_holds₉_atEveryPrime p h) (generatorsOpenStabiliser_holds₄_atEveryPrime p h)

theorem cuspClassMultiplicityOne_holds_atEveryPrime (h : InAtEveryPrime p) : CuspClassMultiplicityOneAtEveryPrime p := KY.cuspClassMultiplicityOne_of_perfectness_atEveryPrime h (twistedConjugationAction_holds₆_atEveryPrime p h) (perfectnessStatement_holds₃_atEveryPrime p h)

theorem keyStatement_holds_atEveryPrime (h : InAtEveryPrime p) : KeyBranchClassStatementAtEveryPrime p :=
  KY.keyStatement_of_hyperplane_points_atEveryPrime h (cuspClassMultiplicityOne_holds_atEveryPrime p h) (hyperplanePointGivesClass_holds₄_atEveryPrime p h) (generatorsOpenStabiliser_holds₄_atEveryPrime p h) (twistedConjugationAction_holds₆_atEveryPrime p h) (genusZeroGroupCentreless_holds_atEveryPrime p h) (padicPowers_holds₃_atEveryPrime p) (perfectnessStatement_holds₃_atEveryPrime p h)
    (algebraicFormsSpan_holds₉_atEveryPrime p h) limitSetNonemptyStable_holds₂ fun M => ⟨hyperplanePointsTendToPlace_holds _ M, orbitCountBound_holds₅ _ M⟩

theorem towersAtCuspProperties_holds_atEveryPrime (h : InAtEveryPrime p) : TowersAtCuspPropertiesAtEveryPrime p := fun _ _ c0 hn hat =>
  KY.cuspGroupUniquePlace_of_multiplier_ne_zero_atEveryPrime h (keyStatement_holds_atEveryPrime p h) (algebraicFormsSpan_holds₉_atEveryPrime p h) (finiteSetInFiniteExtension_holds_atEveryPrime p h) c0 hn hat fun T hT _ _ _ _ a b c d =>
    S8.exists_multiplier_ne_zero_of_cyc_ne_atEveryPrime h (keyStatement_holds_atEveryPrime p h) (algebraicFormsSpan_holds₉_atEveryPrime p h) (finiteSetInFiniteExtension_holds_atEveryPrime p h) (padicPowers_holds₃_atEveryPrime p) (genusZeroGroupCentreless_holds_atEveryPrime p h) c0 hn hat T hT a b c d

theorem genusZeroFullTowerDegreeBound_of_cofinal_atEveryPrime (h : InAtEveryPrime p) (h91 : CofinalFunctionFieldAtEveryPrime p) : GenusZeroFullTowerDegreeAtEveryPrime p :=
  KY.genusZeroFullTowerDegreeBound_of_sections_atEveryPrime h (hyperplanePointGivesClass_holds₄_atEveryPrime p h) (generatorsOpenStabiliser_holds₄_atEveryPrime p h) (algebraicFormsSpan_holds₉_atEveryPrime p h) (rankFormula_holds₂_atEveryPrime p h) (finiteSetInFiniteExtension_holds_atEveryPrime p h) h91
    fun M => ⟨hyperplaneSectionPullback_holds _ M, orbitCountBound_holds₅ _ M⟩

theorem genusZeroBranchedTowerExists_of_visibleForm_atEveryPrime (h : InAtEveryPrime p) (hC : VisibleFormCombinationOfTowerFormsAtEveryPrime p) : GenusZeroTowerExistsAtEveryPrime p := KY.genusZeroBranchedTowerExists_of_span_atEveryPrime h (algebraicFormsSpan_holds₉_atEveryPrime p h) (finiteSetInFiniteExtension_holds_atEveryPrime p h) hC

theorem cuspSectionTheoremReduction_holds_atEveryPrime : CuspSectionTheoremReductionAtEveryPrime p := by
  intro h hC h83 h91 h92 X A c0 hat hg hn hNS
  obtain ⟨a, b, c⟩ := towersAtCuspProperties_holds_atEveryPrime p h X A c0 (by omega) hat
  obtain ⟨T, hT⟩ := h83 X A (genusZeroBranchedTowerExists_of_visibleForm_atEveryPrime p h hC X A hg hn hNS) a b c
  haveI := (h.gal X A T.toPre0AtEveryPrime ⊤ isOpen_univ).1
  exact h92 X A T hg hn hT (genusZeroFullTowerDegreeBound_of_cofinal_atEveryPrime p h h91 X A T hg hT)

theorem picardReductionImplication_holds₃_atEveryPrime : TowerFormsPoints.GenusZeroSplitTheoremOfTowersAtEveryPrime p := fun h hC h83 h91 h92 hR => hR (cuspSectionTheoremReduction_holds_atEveryPrime p h hC h83 h91 h92)

end AbsoluteGrothendieck.TowerFormsPoints
