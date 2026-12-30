import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Tower.ScalingLemmas
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem top_at_smul_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x c : z.G.CC) (hc : c ≠ 0) (y : Fin (M.d + 1) → z.G.CC) :
    z.BlockHasPointAt x (c • y) ↔ z.BlockHasPointAt x y := by
  refine and_congr_right fun _ => forall_congr' fun k => ⟨fun ⟨la, h⟩ => ⟨la * c, fun j => ?_⟩,
    fun ⟨la, h⟩ => ⟨la * c⁻¹, fun j => ?_⟩⟩
  · rw [h j, Pi.smul_apply, smul_eq_mul, mul_assoc]
  · rw [h j, Pi.smul_apply, smul_eq_mul]
    field_simp

theorem visible_smul_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (c : z.G.CC) (hc : c ≠ 0) (y : Fin (M.d + 1) → z.G.CC)
    (h : z.IsVisiblePoint₂ y) : z.IsVisiblePoint₂ (c • y) := by
  obtain ⟨h1, XX, h2, h3⟩ := h
  refine ⟨smul_ne_zero hc h1, XX, h2, ?_⟩
  have : z.etaAt XX (c • y) = z.etaAt XX y := by
    funext i k
    classical
    unfold PtAtEveryPrime.etaAt
    exact Finset.sum_congr (Finset.filter_congr fun x _ => top_at_smul_atEveryPrime z x c hc y) fun _ _ => rfl
  rwa [this]

theorem top_beta_add_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [PtAtEveryPrime.β, form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower

end
