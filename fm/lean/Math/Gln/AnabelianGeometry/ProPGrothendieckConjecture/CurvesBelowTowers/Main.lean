import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Assembly.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Main

noncomputable section
namespace ProPGrothendieck
theorem surfaceTowerTheorem_and_surfaceQuotientCurveDescent : CurvesBelowTowersStatements.AllSubPadicSurfaceTowerHasSolution ∧ CurvesBelowTowersStatements.AllSurfaceTowerTheorem ∧ SurfaceQuotientCurveDescent := curvesBelowTowers_full_conjunction.2.2.2.2.2.2.2.2.2 (fun p _ Q _ _ _ _ _ _ _ a b => loc_holds_surface p Q a b)
  fun p _ k _ _ _ Q _ _ _ _ _ _ _ a b => unq_holds_surface p k Q a b
theorem surfaceQuotientCurveDescent_holds : SurfaceQuotientCurveDescent := surfaceTowerTheorem_and_surfaceQuotientCurveDescent.2.2
theorem curvesBelowTowers_statements_and_examples : CurvesBelowTowersStatements.AllPrimesProPKernelProperty ∧ CurvesBelowTowersStatements.AllStabilityUnderConstantExtension ∧ CurvesBelowTowersStatements.AllDescentToCountableConstants ∧ CurvesBelowTowersStatements.AllConstantsEmbedInPadicClosure ∧ CurvesBelowTowersStatements.AllSubPadicSurfaceTowerHasSolution ∧ CurvesBelowTowersStatements.AllSurfaceTowerTheorem ∧ SurfaceQuotientIsProfinite ∧ SurfaceQuotientTowerComparison ∧ GenusOverAlgebraicClosure ∧ SurfaceQuotientCurveDescent ∧ CurvesBelowTowersStatements.SurfaceTowerExample ∧ CurvesBelowTowersStatements.SurfaceQuotientExample :=
  ⟨pk, bst_holds, descent_to_countable_constants, emb, surfaceTowerTheorem_and_surfaceQuotientCurveDescent.1, surfaceTowerTheorem_and_surfaceQuotientCurveDescent.2.1, surfaceQuotientIsProfinite_holds, br1_holds, gk_holds, surfaceQuotientCurveDescent_holds, memT_holds₂, memA_holds⟩
end ProPGrothendieck
