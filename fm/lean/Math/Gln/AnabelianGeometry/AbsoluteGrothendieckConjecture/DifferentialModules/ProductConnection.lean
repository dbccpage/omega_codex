import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.PointFamily
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebraMaps.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.SeriesSubstitution.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.ClosedSubfields.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebrasOverFamily.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.ModulesAtPoints.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.FamilyToConnection.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostInvariantElements.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostInvariantLimits.Main

namespace AbsoluteGrothendieck.DifferentialModuleFamily

theorem familyAlmostInvariantElements_holds (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] (μ0 : ℝ) (m k r : ℕ) : AuxiliaryStatement₂ p CC μ0 m k r :=
  inv_of_C1 p CC μ0 m k r (oneVariableSubstitution_holds CC m) (oneVariableSeriesInclusion_holds CC m) (inv1_main p CC μ0 m k r (oneVariableSubstitution_holds CC m))

theorem productGroupConnectionSplitting_holds (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.LeafAlmostInvariantDescent.ProductGroupConnectionSplitting p :=
  connection_of_pointFamilyModulesExist p familySplitting_holds
    (fun CC _ _ _ _ _ μ0 m k r => edgeThicknessClass2_of_substitution_inclusion p CC μ0 m k r (oneVariableSubstitution_holds CC m) (oneVariableSeriesInclusion_holds CC m))
    (fun CC _ _ _ _ _ μ0 m k r => pointFamilySubfieldsExist_holds p CC μ0 m k r (oneVariableSeriesInclusion_holds CC m))
    (fun CC _ _ _ _ _ μ0 m k r => towerFieldIsUnionOfCurveFields_holds₈ p CC μ0 m k r (phi_main CC m) (gaussPointsExist_holds CC m) (oneVariableSubstitution_holds CC m) (oneVariableSeriesInclusion_holds CC m))
    (fun CC _ _ _ _ _ μ0 m k r => pointFamilyModulesExist_holds p CC μ0 m k r)
    (fun CC _ _ _ _ _ μ0 m k r => familyAlmostInvariantElements_holds p CC μ0 m k r)
    (fun CC _ _ _ _ _ μ0 m k r => familyBoundAndSplitting_of_actionOnCurveDatum p CC μ0 m k r (gr_act CC μ0 r) (oneVariableSeriesInclusion_holds CC m))

end AbsoluteGrothendieck.DifferentialModuleFamily
