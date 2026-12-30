import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Descent.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Isomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.EquivariantEmbeddingUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.TowersOverCountableConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.TowerMapDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.DoubleCover
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.FiniteConstants

noncomputable section
namespace ProPGrothendieck
theorem inH_holds : ConstantDescentStatements := ⟨fun p _ k _ _ _ Q _ _ _ _ _ _ g a b K _ _ _ => bst_holds p k Q g a b K,
  fun p _ k _ _ _ Q _ _ _ _ _ _ g a b K _ _ _ => descent_to_countable_constants p k Q g a b K, emb⟩
theorem memA_holds : CurvesBelowTowersStatements.SurfaceQuotientExample := example_of_surface_quotient_comparison (im_of inF pk geometricGroup_comparison prp_holds restrictionToConstantsOpenSurjective_holds curveWithDoubleCoverExists_holds) br1_holds
theorem inQ_of_loc_of_unq (hL : CurvesBelowTowersStatements.AllPadicSurfaceTowerHasSolution) (hU : CurvesBelowTowersStatements.AllSurfaceTowerSolutionUnique) : PadicConstantsStatements := ⟨fun p _ => ine_holds₂ p, fun p _ Q _ _ _ _ _ _ _ a b => sta_holds p Q a b,
  fun p _ Q _ _ _ _ _ _ g a b => hL p Q g a b, fun p _ Q _ _ _ _ _ _ _ a b => iso_holds_surface p Q a b,
  fun p _ k _ _ _ Q _ _ _ _ _ _ g a b => hU p k Q g a b⟩
theorem curvesBelowTowers_full_conjunction : CurvesBelowTowersStatements.AllPrimesProPKernelProperty ∧ CurvesBelowTowersStatements.AllStabilityUnderConstantExtension ∧ CurvesBelowTowersStatements.AllDescentToCountableConstants ∧ CurvesBelowTowersStatements.AllConstantsEmbedInPadicClosure ∧ SurfaceQuotientIsProfinite ∧ SurfaceQuotientTowerComparison ∧ GenusOverAlgebraicClosure ∧ CurvesBelowTowersStatements.SurfaceTowerExample ∧ CurvesBelowTowersStatements.SurfaceQuotientExample ∧ (CurvesBelowTowersStatements.AllPadicSurfaceTowerHasSolution → CurvesBelowTowersStatements.AllSurfaceTowerSolutionUnique → CurvesBelowTowersStatements.AllSubPadicSurfaceTowerHasSolution ∧ CurvesBelowTowersStatements.AllSurfaceTowerTheorem ∧ SurfaceQuotientCurveDescent) :=
  ⟨pk, bst_holds, descent_to_countable_constants, emb, surfaceQuotientIsProfinite_holds, br1_holds, gk_holds, memT_holds₂, memA_holds, fun hL hU =>
    ⟨fun p _ k _ _ _ Q _ _ _ _ _ _ _ a b K _ _ _ => all_subPadic_tower_solution_of_descent inF (inQ_of_loc_of_unq hL hU) inH_holds p k Q a b K,
     fun p _ k _ _ _ Q _ _ _ _ _ _ _ a b K _ _ _ => th_of inF (inQ_of_loc_of_unq hL hU) inH_holds (allEquivariantEmbeddingUnique_of_quotientTowerExists inF (inQ_of_loc_of_unq hL hU) allQuotientTowerExists_holds) p k Q a b K,
     br3_of_unq hU⟩⟩
end ProPGrothendieck
