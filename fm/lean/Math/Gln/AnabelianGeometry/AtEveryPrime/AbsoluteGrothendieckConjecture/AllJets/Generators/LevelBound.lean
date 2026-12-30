import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Generators.LevelBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.InductionSteps.Bound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets.GeneratorDifferences
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem functionNormBound_allJets_holds_atEveryPrime : DepthThreeToAllJets.FunctionNormBoundAtEveryPrime p := by
  classical
  intro B0 c T hS V hV
  obtain ⟨hVn, hVo, hN0⟩ := hV
  have hT := hS.2
  have hC := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B0 c
  have hp : 2 ≤ p := hC.1.1
  obtain ⟨hPV, RV, bV, μV, hbV, hμV⟩ := hC.2.2 V hVo
  have hNo : ∀ k, IsOpen (st_M p V k : Set c.F) := fun k =>
    Subgroup.isOpen_mono (st_M_ge p V k) (nrm_N_open p (MagnusCoordinates.magnusExpansion_holds₂ p) V hVo hPV hbV hμV k)
  have hpos : ∀ x : ℝ, 0 ≤ (p : ℝ) ^ x := fun x => Real.rpow_nonneg (Nat.cast_nonneg p) x
  refine ⟨fun k => ⟨st_M_normal p V hVn k, hNo k, st_M_N p V hN0 k⟩, fun j => ?_⟩
  rcases j with _ | j
  · refine ⟨0, le_rfl, fun k h hh C hC y => ?_⟩
    rw [nrm_pol_zero p _ h hh, map_zero, Pi.zero_apply, norm_zero, zero_mul, zero_mul]
  · obtain ⟨R0, b0, hb0⟩ := hC.1.2.2.2.1
    have hBH : IsFreeProPContinuousActionAtEveryPrime p B0.H0 c.F c.ρ b0 := ⟨hp, hC.1.2.1, hC.1.2.2.1, hb0, hC.1.2.2.2.2.1⟩
    obtain ⟨a, hc⟩ := augmentationQuotientBound_holds_atEveryPrime p B0.H0 c.F c.ρ R0 b0 V j hBH hVn hVo
    refine ⟨(p : ℝ) ^ a, hpos a, fun k h hh C hCb y => ?_⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    rw [mul_comm ((p : ℝ) ^ a), ← Real.rpow_natCast, ← Real.rpow_add hp0]
    have : (st_M p V k).Normal := st_M_normal p V hVn k
    have : Finite (c.F ⧸ st_M p V k) := Subgroup.quotient_finite_of_isOpen _ (hNo k)
    haveI : Fintype (c.F ⧸ st_M p V k) := Fintype.ofFinite _
    obtain ⟨-, R, b, μ, hb, hμ⟩ := hC.2.2 (st_M p V k) (hNo k)
    obtain ⟨ν, H, B, hν, hH, hDat, -, hrep⟩ := FirstOrderJetsCompleteCurves.U.completedGroupAlgebraCoordinates_holds_atEveryPrime p B0.H0 c.F c.ρ hC (st_M p V k) (hNo k) R b μ hb hμ j
    obtain ⟨d, rfl, hd⟩ := hrep h hh
    obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative_atEveryPrime p _ H B hp hDat.1 hDat.2.1
    have hνρ : ∀ σ : B0.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ y i, ν (c.ρ σ y) i = ∑ i', B σ i i' * ν y i' := by
      intro σ hσ y i
      have e := hDat.2.2 σ hσ y i
      rwa [ac, dif_pos σ.2] at e
    have hΘb := hc k (st_M p V k) (hNo k) (st_M_le p V k) (st_M_comm p V k) (st_M_pow p V k)
      R b μ ν hb hμ hν H B Θ hDat.1 hH hνρ hDat.2.1 hΘ
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hCb 1)
    rw [hT _ H ν B Θ hDat hΘ d]
    apply nrm_co_bound p _ ν (mul_nonneg (hpos _) hC0)
    intro i'
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (hpos _) hC0)
    intro i _
    rw [norm_mul, mul_comm ‖d i‖]
    exact mul_le_mul (hΘb i i') (hd C hCb i) (norm_nonneg _) (hpos _)

end

end AbsoluteGrothendieck.DepthThreeToAllJets.GeneratorDifferences
