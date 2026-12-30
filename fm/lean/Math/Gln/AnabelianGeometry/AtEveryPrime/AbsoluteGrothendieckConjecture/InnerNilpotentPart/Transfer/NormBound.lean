import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.Transfer.NormBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.InductionSteps.Bound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.GroupStatements


namespace AbsoluteGrothendieck.InnerNilpotentPart.TransferCorestriction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]
open AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds

theorem normBoundOnLevel_holds_atEveryPrime : NormBoundOnLevelAtEveryPrime p := by
  classical
  intro B0 c T hT
  have hC : FirstOrderJetsCompleteCurves.CtxAtEveryPrime p c.ρ := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B0 c
  have hp : 2 ≤ p := hC.1.1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpos : ∀ x : ℝ, 0 ≤ (p : ℝ) ^ x := fun x => Real.rpow_nonneg (Nat.cast_nonneg p) x
  obtain ⟨R0, b0, hb0⟩ := hC.1.2.2.2.1
  have hBH : IsFreeProPContinuousActionAtEveryPrime p B0.H0 c.F c.ρ b0 := ⟨hp, hC.1.2.1, hC.1.2.2.1, hb0, hC.1.2.2.2.2.1⟩
  obtain ⟨e, he⟩ := FirstOrderJetsCompleteCurves.InductionSteps.augmentationQuotientBound_holds_atEveryPrime p B0.H0 c.F c.ρ R0 b0 ⊤ 2 hBH inferInstance (by simp)
  refine ⟨max 1 ((p : ℝ) ^ e), le_max_left _ _, fun k M hM h hh C hCb y => ?_⟩
  have : M.Normal := hM.1.1
  have hMo : IsOpen (M : Set c.F) := hM.1.2.1
  have : Finite (c.F ⧸ M) := Subgroup.quotient_finite_of_isOpen _ hMo
  haveI : Fintype (c.F ⧸ M) := Fintype.ofFinite _
  obtain ⟨-, R, b, μ, hb, hμ⟩ := hC.2.2 M hMo
  obtain ⟨ν, H, B, hν, hH, hDat, -, hrep⟩ := FirstOrderJetsCompleteCurves.U.completedGroupAlgebraCoordinates_holds_atEveryPrime p B0.H0 c.F c.ρ hC M hMo R b μ hb hμ 2
  obtain ⟨d, rfl, hd⟩ := hrep h hh
  obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative_atEveryPrime p _ H B hp hDat.1 hDat.2.1
  have hνρ : ∀ σ : B0.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ y i, ν (c.ρ σ y) i = ∑ i', B σ i i' * ν y i' := by
    intro σ hσ y i
    have e := hDat.2.2 σ hσ y i
    rwa [ac, dif_pos σ.2] at e
  have hΘb := he k M hMo le_top (fun u _ v _ => hM.2.1 u v) (fun v _ => hM.2.2 v)
    R b μ ν hb hμ hν H B Θ hDat.1 hH hνρ hDat.2.1 hΘ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hCb 1)
  have hle : (p : ℝ) ^ ((k : ℝ) + e) ≤ max 1 ((p : ℝ) ^ e) * (p : ℝ) ^ k := by
    rw [Real.rpow_add hp0, Real.rpow_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hle hC0)
  rw [hT _ H ν B Θ hDat hΘ d]
  apply nrm_co_bound p _ ν (mul_nonneg (hpos _) hC0)
  intro i'
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (hpos _) hC0)
  intro i _
  rw [norm_mul, mul_comm ‖d i‖]
  exact mul_le_mul (hΘb i i') (hd C hCb i) (norm_nonneg _) (hpos _)

end

end AbsoluteGrothendieck.InnerNilpotentPart.TransferCorestriction
