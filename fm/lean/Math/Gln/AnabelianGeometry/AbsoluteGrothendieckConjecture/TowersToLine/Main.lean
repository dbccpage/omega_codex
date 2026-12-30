import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.BranchPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NearbyPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.PointClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.CuspClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.CurveSum
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.NonzeroMultiplier
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.FunctionFields.LinearSystemDegree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.Rank
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.Span
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.HyperplanePoints.Generators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.HyperplanePoints.TwistedFiniteOrbit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.DerivationsRegularForms.FiniteExtension

namespace AbsoluteGrothendieck.TowerFormsPoints
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers

theorem constantClassDimensionBound_holds₄ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] :
    ConstantClassDimensionBound k M := FunctionFieldLemmas.constantClassDimensionBound_holds₃ k M

theorem orbitCountBound_holds₅ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] :
    OrbitCountBound k M := FunctionFieldLemmas.orbitCountBound_of_functionField k M

theorem hyperplaneSectionPullback_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] :
    HyperplaneSectionPullback k M := FunctionFieldLemmas.hyperplaneSectionPullback_of_functionField k M

theorem chainOfLevels_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] :
    ChainStatement k M := DerivationsRegularForms.chainOfLevels_of_functionField k M

theorem hyperplanePointsTendToPlace_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] :
    HyperplanePointsTendToPlace k M := KY.hyperplanePointsTendToPlace_of_functionField k M

theorem hyperplaneResidueSumZero_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] :
    HyperplaneResidueSumZero k M := KY.hyperplaneResidueSumZero_of_functionField k M

theorem uniqueValuationOverGauss_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] :
    RegularityStatement k M := KY.uniqueValuationOverGauss_of_functionField k M

theorem limitSetNonemptyStable_holds₂ : LimitProperties := FunctionFieldLemmas.limitSetNonemptyStable_proof

variable (p : ℕ) [Fact p.Prime]

theorem padicPowers_holds₃ : PadicPowers p := CU.padicPowers_proof
theorem genusZeroGroupCentreless_holds (h : In p) : CentraliserProperties p := CU.genusZeroGroupCentreless_of_in p h
theorem perfectnessStatement_holds₃ (h : In p) : PerfectnessStatement p := CU.perfectnessStatement_of_in p h
theorem rankFormula_holds₂ (h : In p) : RankFormula p := CU.rankFormula_of_in p h
theorem algebraicFormsSpan_holds₉ (h : In p) : AlgebraicFormsSpan p := CU.algebraicFormsSpan_of_in p h
theorem finiteSetInFiniteExtension_holds (h : In p) : FiniteSetInFiniteExtension p := DerivationsRegularForms.finiteSetInFiniteExtension_of_in p h
theorem twistedConjugationAction_holds₆ (h : In p) : TowerFormsPoints.TwistedConjugationAction p := PT.pt_Tw p h
theorem generatorsOpenStabiliser_holds₄ (h : In p) : GeneratorsOpenStabiliser p := PT.pt_Gens p h
theorem hyperplanePointGivesClass_holds₄ (h : In p) : HyperplanePointGivesBlock p := KY.hyperplanePointGivesClass_of_span₅ h (algebraicFormsSpan_holds₉ p h) (generatorsOpenStabiliser_holds₄ p h)
theorem cuspClassMultiplicityOne_holds (h : In p) : CuspClassMultiplicityOne p := KY.cuspClassMultiplicityOne_of_perfectness h (twistedConjugationAction_holds₆ p h) (perfectnessStatement_holds₃ p h)
theorem keyStatement_holds (h : In p) : KeyBranchClassStatement p :=
  KY.keyStatement_of_hyperplane_points h (cuspClassMultiplicityOne_holds p h) (hyperplanePointGivesClass_holds₄ p h) (generatorsOpenStabiliser_holds₄ p h) (twistedConjugationAction_holds₆ p h) (genusZeroGroupCentreless_holds p h) (padicPowers_holds₃ p) (perfectnessStatement_holds₃ p h)
    (algebraicFormsSpan_holds₉ p h) limitSetNonemptyStable_holds₂ fun M => ⟨hyperplanePointsTendToPlace_holds _ M, orbitCountBound_holds₅ _ M⟩
theorem towersAtCuspProperties_holds (h : In p) : TowersAtCuspProperties p := fun _ _ c0 hn hat =>
  KY.cuspGroupUniquePlace_of_multiplier_ne_zero h (keyStatement_holds p h) (algebraicFormsSpan_holds₉ p h) (finiteSetInFiniteExtension_holds p h) c0 hn hat fun T hT _ _ _ _ a b c d =>
    S8.exists_multiplier_ne_zero_of_cyc_ne h (keyStatement_holds p h) (algebraicFormsSpan_holds₉ p h) (finiteSetInFiniteExtension_holds p h) (padicPowers_holds₃ p) (genusZeroGroupCentreless_holds p h) c0 hn hat T hT a b c d
theorem genusZeroFullTowerDegreeBound_of_cofinal (h : In p) (h91 : CofinalFunctionField p) : GenusZeroFullTowerDegree p :=
  KY.genusZeroFullTowerDegreeBound_of_sections h (hyperplanePointGivesClass_holds₄ p h) (generatorsOpenStabiliser_holds₄ p h) (algebraicFormsSpan_holds₉ p h) (rankFormula_holds₂ p h) (finiteSetInFiniteExtension_holds p h) h91
    fun M => ⟨hyperplaneSectionPullback_holds _ M, orbitCountBound_holds₅ _ M⟩
theorem genusZeroBranchedTowerExists_of_visibleForm (h : In p) (hC : VisibleFormCombinationOfTowerForms p) : GenusZeroTowerExists p := KY.genusZeroBranchedTowerExists_of_span h (algebraicFormsSpan_holds₉ p h) (finiteSetInFiniteExtension_holds p h) hC

theorem cuspSectionTheoremReduction_holds : CuspSectionTheoremReduction p := by
  intro h hC h83 h91 h92 X A c0 hat hg hn hNS
  obtain ⟨a, b, c⟩ := towersAtCuspProperties_holds p h X A c0 (by omega) hat
  obtain ⟨T, hT⟩ := h83 X A (genusZeroBranchedTowerExists_of_visibleForm p h hC X A hg hn hNS) a b c
  haveI := (h.gal X A T.toPre0 ⊤ isOpen_univ).1
  exact h92 X A T hg hn hT (genusZeroFullTowerDegreeBound_of_cofinal p h h91 X A T hg hT)

theorem picardReductionImplication_holds₃ : TowerFormsPoints.GenusZeroSplitTheoremOfTowers p := fun h hC h83 h91 h92 hR => hR (cuspSectionTheoremReduction_holds p h hC h83 h91 h92)

end AbsoluteGrothendieck.TowerFormsPoints
