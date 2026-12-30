import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.GroupsAndGraphSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.PrimeOrderCount.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.DistinguishedOperator.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Main

namespace AbsoluteGrothendieck.LeglessGraphSystems
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem leglessGraphSystems_BrL : PrimeOrderCountFormula p := PrimeOrderCount.primeOrderCountFormula_holds p
theorem distinguishedOperator_holds : LevelTreeOperatorExists p := DistinguishedOperator.distinguishedOperator_main p
theorem closedNodal_of_levels_of_invariantCentral (h : FormStatement p) (h' : In p) : ClosedGroupLevels.AuxiliaryLevelStatement p :=
  LeglessChains.ch0_F p (graphSystemWithoutLegs_of_openSubgroupFormulation p h) (leglessGraphSystems_BrA p) (leglessGraphSystems_BrR p) (leglessGraphSystems_BrL p) (openSubgroup_restriction_holds p) (leglessGraphSystems_Br1 p) (distinguishedOperator_holds p) largeOrderCharacters_holds
    OperatorCentralisers.openSubgroupIsSurfaceGroup_holds₂ h'
theorem leglessGraphSystems_In : In p :=
  ⟨ClosedGroupLevels.levelTrees_holds₂ p, ClosedGroupLevels.oneCuspOpenSubgroup_holds₂ p, ClosedGroupLevels.levelKernelGroups_holds p, ClosedGroupLevels.treeComparison_holds₂ p, ClosedGroupLevels.riemannHurwitzFormula_holds₂ p, ClosedGroupLevels.unramifiedOfTrivialVertexKernels_holds₄ p,
    ClosedGroupLevels.levelNodeIffTree_holds p, ClosedGroupLevels.nodeBelowLevel_holds p, ClosedGroupLevels.compatibleCharacterCountEq_holds p, ClosedGroupLevels.orbitCountBound_holds₂ p, ClosedGroupLevels.cyclotomicCharacterLaws_holds₃ p, ClosedGroupLevels.invertedEdgeVanishes_holds₂ p,
    ClosedGroupLevels.closedGroupLevels_Eq p, ClosedGroupLevels.level_identification_holds p⟩
theorem closedNodal_of_openSubgroupFormulation (h : FormStatement p) : ClosedGroupLevels.AuxiliaryLevelStatement p := closedNodal_of_levels_of_invariantCentral p h (leglessGraphSystems_In p)

end
end AbsoluteGrothendieck.LeglessGraphSystems
