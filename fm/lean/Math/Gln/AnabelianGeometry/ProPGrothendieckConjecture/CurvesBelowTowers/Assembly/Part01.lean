import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.TowerOfQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.ProPSurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.LargestUnramifiedQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.CurveToSolutionSubfield
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.SolutionSubfieldToCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.CurveBelowCriterion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.SmallLifts
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Examples
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Stability
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting

noncomputable section
namespace ProPGrothendieck
theorem rep_holds_curvesBelowTowers : CurvesBelowTowersStatements.QuotientHasTower := geometricQuotientTower_of geometricGroup_comparison
theorem br1_holds : SurfaceQuotientTowerComparison := surfaceQuotientTowerComparison_of_galoisActsOnTower rep_holds_curvesBelowTowers restrictionToConstantsOpenSurjective_holds galoisActsOnTower_holds
theorem gk_holds : GenusOverAlgebraicClosure := genusOverAlgebraicClosure_of_groupComparison geometricGroup_comparison rep_holds_curvesBelowTowers
theorem twi_holds₂ : CurvesBelowTowersStatements.AllSolutionsMoveAlongTwist := fun k _ _ _ Q _ _ _ _ _ _ => twi_holds k Q
theorem bst_holds : CurvesBelowTowersStatements.AllStabilityUnderConstantExtension := smallLift_constantExtension_of (fun k _ _ _ k' _ _ _ Q _ _ _ _ _ _ => glu_holds₂ k k' Q) (fun k _ _ _ Q _ _ _ _ _ _ => ga_holds₂ k Q) twi_holds₂
theorem br3_of_unq (hU : CurvesBelowTowersStatements.AllSurfaceTowerSolutionUnique) : SurfaceQuotientCurveDescent :=
  surfaceQuotientCurveDescent_of_towerComparison (curve_gives_solutionSubfield_of_genusOverAlgebraicClosure prp_holds rep_holds_curvesBelowTowers gk_holds) (solution_gives_curve_of_surfaceTowerSolutionUnique geometricGroup_comparison surfaceQuotientIsProfinite_holds br1_holds gk_holds twi_holds₂ hU) hU surfaceQuotientIsProfinite_holds br1_holds
theorem memT_holds₂ : CurvesBelowTowersStatements.SurfaceTowerExample := tower_example_of_stable_of_inertia (fun p _ Q _ _ _ _ _ _ _ a b => sta_holds p Q a b) fun p _ => ine_holds₂ p
theorem curvesBelowTowers_first_conjunction : CurvesBelowTowersStatements.AllPrimesProPKernelProperty ∧ CurvesBelowTowersStatements.AllStabilityUnderConstantExtension ∧ CurvesBelowTowersStatements.AllConstantsEmbedInPadicClosure ∧ SurfaceQuotientIsProfinite ∧ SurfaceQuotientTowerComparison ∧ GenusOverAlgebraicClosure ∧ (CurvesBelowTowersStatements.AllSurfaceTowerSolutionUnique → SurfaceQuotientCurveDescent) ∧ CurvesBelowTowersStatements.SurfaceTowerExample ∧ (SurfaceQuotientExamples → CurvesBelowTowersStatements.SurfaceQuotientExample) :=
  ⟨pk, bst_holds, emb, surfaceQuotientIsProfinite_holds, br1_holds, gk_holds, br3_of_unq, memT_holds₂, fun h => example_of_surface_quotient_comparison h br1_holds⟩
end ProPGrothendieck
