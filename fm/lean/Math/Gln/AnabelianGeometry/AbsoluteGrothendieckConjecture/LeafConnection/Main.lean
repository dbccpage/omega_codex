import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinatesAndNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.Reduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.Assembly.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelDescent.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelDescent.BoundedGrowth
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DiscBasis.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateChange.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.ProductConnection

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent
variable (p : ℕ) [Fact p.Prime]

theorem levelZeroModuleExists_holds₂ : LevelZeroModuleExists₂ p := LevelZeroModule.m0_main p (coordinateNormProperties_holds p) (functionsDirectSumDecomposition_holds₂ p)
theorem directImageBound_holds : DirectImageBound₂ p := LevelDescent.directImageBound_of_comparison_norm (comparisonStatement_holds₂ p) (coordinateNormProperties_holds p)
theorem graphGivesLevelTrees_holds₃ : SpecialCaseStatement p := LevelDescent.graphGivesLevelTrees_of_comparison (comparisonStatement_holds₂ p) (coordinateNormProperties_holds p)
theorem latticeStatement_holds₂ : LatticeStatement p := DiscBasis.latticeStatement_of_lineLatticeStatement p (lineLatticeStatement_holds p) (comparisonStatement_holds₂ p) (coordinateNormProperties_holds p) (functionsDirectSumDecomposition_holds₂ p)
theorem coordinateChangeSplitting_holds : CoordinateChangeSplitting p := by apply CoordinateChange₂.coordinateChangeSplitting_of_normProperties; exacts [coordinateNormProperties_holds p, functionsDirectSumDecomposition_holds₂ p]
theorem invariantCentralSubgroupOfLeadingForms_holds₃ : AssemblyStatement p := LeafConnectionAssembly.as_asm p
theorem picardReductionImplication_holds₄ : ThickLeafTheoremOfSplitting p := top_of p (invariantCentralSubgroupOfLeadingForms_holds₃ p) (productCoordinatesExist_holds₂ p) (galoisTheoryStatement_holds₂ p) (extensionStatement_holds₃ p) (levelZeroModuleExists_holds₂ p) (directImageExists_holds p)
  (directImageBound_holds p) (latticeStatement_holds₂ p) (leafAlmostInvariantFromLowLevel_holds₂ p) (coordinateChangeSplitting_holds p) (graphGivesLevelTrees_holds₃ p)
theorem thickLeafTheorem_holds : AbsoluteGrothendieck.T0.ThickLeafTheorem p := picardReductionImplication_holds₄ p (AbsoluteGrothendieck.DifferentialModuleFamily.productGroupConnectionSplitting_holds p)

end AbsoluteGrothendieck.LeafAlmostInvariantDescent
