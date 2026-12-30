import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Chains.Triviality.Part04
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Chains.ExtensionToKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Chains.Triviality.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Chains.Propagation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Chains.TwoLevelTrees
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.OpenSubgroupRestriction.Operators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SurfaceGroupCharacters.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Centralisers.Main02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Centralisers.OpenSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SubgroupGraphs.EdgeGroupGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SubgroupGraphs.ReturnPaths

namespace AbsoluteGrothendieck.LeglessGraphSystems
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem vertexKernelTriviality_SU_holds : InvariantOpenTripleExists p := SurfaceGroupCharacters.surfaceGroupSetup_holds p
theorem twistedCocycles_holds : Z_Cut p := SurfaceGroupCharacters.twistedCocycles_surface p
omit [Fact p.Prime] in
theorem largeOrderCharacters_holds : Chr_Cut := SurfaceGroupCharacters.largeOrderCharacters_surface
omit [Fact p.Prime] in
theorem leglessGraphSystems_Comm : Comm_Cut := OperatorCentralisers.commuting_elements_holds
omit [Fact p.Prime] in
theorem centraliserTheorem_holds₂ : CentraliserTheorem := OperatorCentralisers.centraliserTheorem_holds₃
theorem leglessGraphSystems_Core : Core_Cut p := OperatorCentralisers.invariant_levels_core_holds p
theorem leglessGraphSystems_Ult (h : FormStatement p) : Ult_Cut p := OperatorCentralisers.ult_of_openSubgroupFormulation p h
theorem orbitLength_count_holds : Cnt_Cut p := FixedLifts.orbitLength_count p
theorem vertexKernelTriviality_PE_holds : PrimeToLPowerHasPPowerOrder p := FixedLifts.trivialPowers_holds p
theorem fixedLifts_holds₂ : Lift_Cut p := FixedLifts.fixed_lifts_of_vertices_and_paths p
theorem vertexKernelTriviality_NC_holds : CommutatorGroupsNotCyclic p := FixedLifts.commutator_not_cyclic_of_core p (leglessGraphSystems_Core p)
theorem vertexKernelSecondStep_holds₂ : VertexKernelSecondStep p := LeglessChains.ch0_two p (twistedCocycles_holds p) centraliserTheorem_holds₂
theorem vertexKernelThirdStep_holds₂ : VertexKernelThirdStep p := LeglessChains.ch0_three p
theorem vertexKernelFourthProperty_of_openSubgroupFormulation (h : FormStatement p) : VertexKernelFourthProperty p :=
  LeglessChains.ch0_four p (leglessGraphSystems_Core p) (leglessGraphSystems_Ult p h) (orbitLength_count_holds p) (vertexKernelTriviality_PE_holds p) (fixedLifts_holds₂ p) (vertexKernelTriviality_NC_holds p)
theorem graphSystemWithoutLegs_of_openSubgroupFormulation (h : FormStatement p) : GraphSystemTheoremWithoutLegs p :=
  LeglessChains.ch0_fs p (vertexKernelTriviality_SU_holds p) largeOrderCharacters_holds (vertexKernelSecondStep_holds₂ p) (vertexKernelThirdStep_holds₂ p) (vertexKernelFourthProperty_of_openSubgroupFormulation p h)
theorem leglessGraphSystems_BrA : OperatorActionAndEdges p := SubgroupGraphs.operatorActionAndEdges_holds
theorem leglessGraphSystems_BrR : ReturnPathsExist p := SubgroupGraphs.returnPathsExist_holds
theorem openSubgroup_restriction_holds : Res_Cut p := OpenSubgroupRestriction.openSubgroup_restriction_main p
theorem leglessGraphSystems_Br1 : OneAndTwoLevelProperties p := LeglessChains.oneAndTwoLevelProperties_holds p

end
end AbsoluteGrothendieck.LeglessGraphSystems
