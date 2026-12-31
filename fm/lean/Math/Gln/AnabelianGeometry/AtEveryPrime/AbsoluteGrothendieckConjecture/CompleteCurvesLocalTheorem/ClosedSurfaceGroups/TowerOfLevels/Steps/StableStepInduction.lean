import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Steps.StableStepInduction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.ScAtEveryPrime
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sc_ab_conj {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {w x : X.F} (hw : w ∈ M.V) (hx : x ∈ M.V) :
    M.ab (w * x * w⁻¹) = M.ab x := by
  obtain ⟨-, -, act, c, up, U, hpair, -⟩ := (exists_pair_foxDerivationMatrix₂_atEveryPrime M)
  funext i
  have h : ∀ x ∈ M.V, ∀ y ∈ M.V, M.ab (x * y) i = M.ab x i + M.ab y i := (hpair.2.2.1 i).2
  have h1 : M.ab 1 i = 0 := by
    have := h 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one] at this
    linear_combination -this
  have h2 : M.ab w i + M.ab w⁻¹ i = 0 := by
    rw [← h w hw w⁻¹ (inv_mem hw), mul_inv_cancel, h1]
  rw [h (w * x) (mul_mem hw hx) w⁻¹ (inv_mem hw), h w hw x hx]
  linear_combination h2

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.ScAtEveryPrime

end
