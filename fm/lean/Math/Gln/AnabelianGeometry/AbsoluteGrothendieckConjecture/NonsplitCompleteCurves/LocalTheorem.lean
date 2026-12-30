import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.LocalSection.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.SemidirectProductTransfer.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.PlaceStabiliser.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.Descent.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.WeightCondition.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.Converse.Main

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct
variable (p : ℕ) [Fact p.Prime]

theorem towerProperty_holds₃ : ClosedSurfaceTowers.TowerProperty p := CrossedProductTower.crossedProduct_towerProperty_holds p
theorem classPointsExist_holds₂ : ClosedSurfaceTowers.ClassPointsExist p := CrossedProductTower.classPointsExist_holds p
theorem surfaceGroupCrossedProduct_Sec : Sec_Cut p := PlaceStabiliser.sk_main p (ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Gal p)
theorem surfaceGroupCrossedProduct_Trf : Trf_Cut p := Tf.towers_points_pass_to_semidirect
theorem nonsplit_local_section_holds : Loc_Cut p := Lc.lc_main p (towerProperty_holds₃ p) (classPointsExist_holds₂ p) (surfaceGroupCrossedProduct_Sec p) (surfaceGroupCrossedProduct_Trf p)
theorem nonsplitWeightCondition_holds : WeightOfHodgeTateJetsNonsplit p := WeightCondition₂.weightCondition_of_hodgeTate_jets p
theorem TopE0_of (h : CurveGroupIsomorphisms.Desc p True) : LocalTheoremProPExtension p := localTheoremProPExtension_of_local_of_descent p (nonsplit_local_section_holds p) (CompleteCurveDescent₂.completeCurve_descent_from_open_subgroup p h)
theorem nonsplit_converse_implication_holds : Conv_Of p := Cv.closedSurfaceExtension_converse p

end AbsoluteGrothendieck.SurfaceGroupCrossedProduct
