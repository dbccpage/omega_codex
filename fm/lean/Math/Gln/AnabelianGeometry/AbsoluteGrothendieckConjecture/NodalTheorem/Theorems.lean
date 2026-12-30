import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.GraphOfGroupsAssembly.TheoremFromChain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.GraphOfGroupsAssembly.GeneratorSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.LevelChain.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.HomomorphismCount.RootedMaximalTree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.HomomorphismCount.Count
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexGroupPresentation.ProcyclicGeneratorLifting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexGroupPresentation.PrescribedCuspOrders
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexGroupPresentation.SurfaceVertexGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.TreeMatching.MatchingTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.TreeMatching.TreeRelations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.ChainLimit.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.FaithfulTowerSystems.GraphFixingElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexCurve.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Main

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem
theorem edgeExponents_holds : Exp_Cut := VertexGroupPresentation₂.procyclicGeneratorExponent_holds
theorem procyclicGeneratorLifting_holds : Lift_Cut := VertexGroupPresentation₂.procyclicGeneratorLifting_statement
theorem prescribedCuspOrders_holds : Ord_Cut := VertexGroupPresentation₂.prescribedCuspOrders_statement
theorem surfaceVertexGroups_holds : Pre_Cut := VertexGroupPresentation₂.surfaceVertexGroups_of_exponents_of_cuspOrders edgeExponents_holds prescribedCuspOrders_holds
variable (p : ℕ) [Fact p.Prime]
theorem rootedMaximalTree_holds : Tree_Cut p := NodalHomomorphismCount.rootedMaximalTree_statement p
theorem homomorphismCount_holds : Count_Cut p := NodalHomomorphismCount.ct_count p
theorem treeMatching_holds : Match_Cut p := TreeMatching.treeMatching_of_lifting_of_rootedTree p procyclicGeneratorLifting_holds (rootedMaximalTree_holds p)
theorem treeRelations_holds : Exact_Cut p := TreeMatching.treeRelations_give_all_of_count p (homomorphismCount_holds p) edgeExponents_holds ProfiniteSurfaceGroupLocal.profiniteSurfaceGroupLocal_Fr
theorem chainLimit_holds : Lim_Cut p := ChainLimit.lm_lim p (ProfiniteSurfaceGroupLocal.towerChainUnion_holds p)
theorem graphFixingElements_holds : E1_Cut p := FaithfulTowerSystems.graphFixingElements_statement p
theorem vertexCurve_holds : Vtx_Cut p :=
  VertexCurve₂.vertexCurve_of_surfaceGroupLocal procyclicGeneratorLifting_holds (graphFixingElements_holds p) (ProfiniteSurfaceGroupLocal.profiniteSurfaceGroupLocal_End p) (ProfiniteSurfaceGroupLocal.profiniteSurfaceGroupLocal_Full p) ProfiniteSurfaceGroupLocal.profiniteSurfaceGroupLocal_Fr ProfiniteSurfaceGroupLocal.perfectnessStatement_holds
theorem nodal_typeTheorem_holds : TypeTheorem p := GraphOfGroupsLevels.typeTheorem_of_generators p CurveGroupType.curveGroup_typeTheorem_holds CurveFundamentalGroupGenerators.fundamentalGroupExists_holds CurveFundamentalGroupGenerators.padicAlgClCardContinuum_holds
theorem baseLevel_holds : Base_Cut p := NodalLevelChain.baseLevel_of_malnormality (ProfiniteSurfaceGroupLocal.malnormality_holds p)
theorem higherLevel_holds : Up_Cut p := NodalLevelChain.higherLevel_statement
theorem levelFields_holds : LevelFieldsStatement p := NodalLevelChain.levelFields_statement
theorem levelGroups_holds : LevelGroupsStatement p := LevelGroups.levelGroups_statement p
theorem nodalTheoremProfinite_of_chainOfLevels (h : ChainStatement p) : NodalTheoremProfinite p :=
  GraphOfGroupsLevels.nodalTheoremProfinite_of_chain h (nodal_typeTheorem_holds p) ProfiniteSurfaceGroupLocal.curve_group_quotient_holds ProfiniteSurfaceGroupLocal.profiniteSurfaceGroupLocal_Fr (chainLimit_holds p) (rootedMaximalTree_holds p) (treeMatching_holds p) (homomorphismCount_holds p)
    (treeRelations_holds p) surfaceVertexGroups_holds (graphFixingElements_holds p) (vertexCurve_holds p)
theorem chainOfLevels_of_levelStatements (h : In p) : ChainStatement p := NodalLevelChain.chainOfLevels_of_malnormality_of_freeness h (ProfiniteSurfaceGroupLocal.malnormality_holds p) ProfiniteSurfaceGroupLocal.profiniteSurfaceGroupLocal_Fr
theorem nodalTheoremProfinite_of_levelStatements (h1 : LevelTreeComparison.LevelTrees p) (h2 : LevelTreeComparison.OneCaseStatement p) (h3 : LevelTreeComparison.LevelKernelGroupsProperty p) (h4 : LevelTreeComparison.TwistedConjugationAction p)
    (h5 : LevelTreeComparison.TreeComparison p) (h6 : LevelTreeComparison.TowerComparison p) (h7 : LevelTreeComparison.RiemannHurwitzFormula p) (h8 : LevelTreeComparison.LevelExtensionStatement p) : NodalTheoremProfinite p :=
  nodalTheoremProfinite_of_chainOfLevels p (chainOfLevels_of_levelStatements p ⟨h1, h2, h4, h5, h6, h7, h8, VertexKernelTriviality.vertexKernelsTrivial_of_levelComparison p h1 h2 h3 h5 h7 h8⟩)
end AbsoluteGrothendieck.ProfiniteNodalTheorem
