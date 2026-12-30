import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.Notation.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.SurfaceGroupClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.ClassesAtPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.FormDetection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.ClassVanishing.WeightZeroForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.Defs

section
namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.DiagonalLowerBound₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Nl AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Cl
variable {X : Ctx p} {A : Arith X.toBase}

theorem exists_lower_bound_norm_diagonal_of_ne_zero (hI : In p) {M : L0.Mod X} (z : Pt M) :
    ∃ s : ℝ, ∀ x, z.Cl x → ∀ a, z.E x a a ≠ 0 → (p : ℝ) ^ (-s) ≤ ‖z.E x a a‖ := by
  obtain ⟨XX, hX⟩ := (hI.cl X M z).2.2.2.1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h1 : ∀ u : XX × Fin (M.d + 1), ∀ᶠ s : ℝ in atTop, z.E u.1 u.2 u.2 ≠ 0 → (p : ℝ) ^ (-s) ≤ ‖z.E u.1 u.2 u.2‖ :=
    fun u => by
      by_cases h : z.E u.1 u.2 u.2 = 0
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact (((tendsto_rpow_atBot_of_base_gt_one _ hp1).comp tendsto_neg_atTop_atBot).eventually
          (ge_mem_nhds (norm_pos_iff.2 h))).mono fun _ h _ => h
  obtain ⟨s, hs⟩ := (eventually_all.2 h1).exists
  refine ⟨s, fun x hx a => ?_⟩
  obtain ⟨u, hu, e⟩ := hX.2.2 x hx
  have := hs (⟨u, hu⟩, a)
  simpa only [Pt.E, (((hI.cl X M z).2.2.2.2.2.2.1 u).2.2.2.1 x e).2] using this

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.DiagonalLowerBound₂
end
