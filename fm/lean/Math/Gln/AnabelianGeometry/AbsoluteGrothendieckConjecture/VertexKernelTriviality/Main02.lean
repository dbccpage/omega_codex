import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.ClosedNodalFromLevels
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.Main

namespace AbsoluteGrothendieck.LeglessGraphSystems
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem openSubgroupFormulation_holds : FormStatement p := fun l _ F _ _ _ _ _ _ g α β A Φ hl hg hP =>
  ProLSurfaceCentralSubgroup.centralisingLiftFormulation_holds p l F g α β hg hP hl A Φ
theorem vertexKernelFourthProperty_holds : VertexKernelFourthProperty p := vertexKernelFourthProperty_of_openSubgroupFormulation p (openSubgroupFormulation_holds p)
theorem graphSystemTheoremWithoutLegs_holds : GraphSystemTheoremWithoutLegs p := graphSystemWithoutLegs_of_openSubgroupFormulation p (openSubgroupFormulation_holds p)
theorem closedGroup_withNodes_graphSystem_holds : ClosedGroupLevels.AuxiliaryLevelStatement p := closedNodal_of_openSubgroupFormulation p (openSubgroupFormulation_holds p)

end
end AbsoluteGrothendieck.LeglessGraphSystems
