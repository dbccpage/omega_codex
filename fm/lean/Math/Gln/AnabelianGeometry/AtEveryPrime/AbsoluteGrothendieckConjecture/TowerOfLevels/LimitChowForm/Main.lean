import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LimitChowForm.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.LimitChowForm.LinearIndependence

namespace AbsoluteGrothendieck.W77.LimitChowForm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem limitPointProperties_holds₇_atEveryPrime (hI : InAtEveryPrime p) (hDec : WeightZeroOneDecompositionAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) : LimitPointPropertiesAtEveryPrime p := by
  intro X A hG Φ a l
  obtain ⟨δ, Ch, hF, hK, hD, hB, hAlg, -, hAt⟩ := exists_limitForm_supp_and_visible_limits_atEveryPrime hI hDec hNL hB0 X A hG Φ a l
  refine ⟨hAt, fun y hy => ?_⟩
  obtain ⟨hy1, hyS, hyH⟩ := (hD y).1 hy
  have hnc : ∃ j, y (Φ.ι0 l j) ∉ (Φ.z 0).G.C' := by
    by_contra hc
    push Not at hc
    choose c hc' using fun j => ((Φ.z 0).G.memIffMemRangeEmbedding _).1 (hc j)
    have h0 := eq_zero_of_sum_theta_mul_eq_zero₃ (Φ.z 0).G c (by simpa only [hc'] using hyH)
    have h1 := hc' a
    rw [h0, hy1] at h1
    simp at h1
  obtain ⟨j0, hj0⟩ := hnc
  have hdim := hI.dim (Φ.C 0) ((Φ.M l).d + 1) δ Ch y hF hyS
  have hgen := hI.gen (Φ.C 0) ((Φ.M l).d + 1) y (hdim.2.1 hK)
    ⟨Φ.ι0 l j0, Φ.ι0 l a, fun c hc => hj0 (by
      rw [hy1, div_one] at hc
      exact ((Φ.z 0).G.memIffMemRangeEmbedding _).2 ⟨c, hc.symm⟩)⟩
  refine ⟨?_, hgen.1, hgen.2.1, ⟨j0, hj0⟩, hyH, hAlg y hy, ?_⟩
  · intro e he K _ _ f τ τ' hτ hf hτ' hθ
    exact VisiblePointTransport.nv_conjugate_mem_limit_points_atEveryPrime Φ hI a l δ Ch hF hK hD hy he K f τ τ' hτ hf hτ' hθ
  · intro y' hS h0
    by_contra hne
    obtain ⟨j, hj⟩ := hB y' hne ((hdim.2.2 ℂ_[p] y' hne).2 hK hS)
    exact hj (h0 j)

end

end AbsoluteGrothendieck.W77.LimitChowForm
