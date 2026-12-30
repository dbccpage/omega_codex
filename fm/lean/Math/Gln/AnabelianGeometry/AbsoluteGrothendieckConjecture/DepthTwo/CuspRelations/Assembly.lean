import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.PolydiscOperator

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem tendsto_prime_rpow_sub_nat_zero (C : ℝ) :
    Tendsto (fun k : ℕ => (p : ℝ) ^ (C - (k : ℝ))) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have h : (fun k : ℕ => (p : ℝ) ^ (C - (k : ℝ))) = fun k : ℕ => (p : ℝ) ^ C / (p : ℝ) ^ k := by
    funext k
    rw [Real.rpow_sub hp0, Real.rpow_natCast]
  rw [h]
  exact Tendsto.div_atTop tendsto_const_nhds (tendsto_pow_atTop_atTop_of_one_lt hp1)

theorem foxDerivProjectionVanishing_of_proj_rank_bound (hP1 : senProjIdempotent p) (hP2 : senProjRank p) (hPin : senJetIndependence p)
    (hF : projSandwichZeroOfMinors) (hB : firstOrderMinorBound p) : foxDerivProjectionVanishing p := by
  intro H0 V _ _ _ _ _ _ g gen ρ e hp2 hHyp H a U hFox n Th hM hD y hy
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨-, C0, hC0⟩ := existsBoundedActionDerivative_holds p hp3 H a U hFox.2.2.1
  obtain ⟨C, hC⟩ := hB H0 V g gen ρ e hp2 hHyp H a U hFox C0 y
  refine hF ℂ_[p] g _ _ (hP1 H0 V g gen ρ e hp2 hHyp H a U hFox n Th hM hD)
    (le_of_eq (hP2 H0 V g gen ρ e hp2 hHyp H a U hFox n Th hM hD)) ?_
  intro I J hI hJ
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  refine ge_of_tendsto' (tendsto_prime_rpow_sub_nat_zero p C) fun k => ?_
  obtain ⟨Thk, hMk, hNk, hDk⟩ := hC0 k
  obtain ⟨hPP, hDD⟩ := hPin H0 V g gen ρ e hp2 hHyp H a U hFox n Th hM hD k Thk hMk hDk
  have hDm : firstOrderMatrixCombination p (sharpRootEpsilonSubOne p hp2 n) Th y = firstOrderMatrixCombination p (sharpRootEpsilonSubOne p hp2 k) Thk y := by
    unfold firstOrderMatrixCombination
    exact Finset.sum_congr rfl fun l _ => by rw [hDD l]
  have hyk : ∀ j, ∑ i, y i * senMatrixConstTerm p Thk i j = 0 := by
    intro j
    rw [← hPP]
    exact hy j
  have hk := hC k Thk hMk hDk hNk hyk I J hI hJ
  rw [← hPP, ← hDm] at hk
  exact hk

theorem Core_of_pieces (hP1 : senProjIdempotent p) (hP2 : senProjRank p)
    (hPin : senJetIndependence p) (hF : projSandwichZeroOfMinors) (hRankTw : torsionPointKernelRank p)
    (hRank0 : idempotentKernelRank) (hEv0 : oneSubSenMatrixAtZero p) (hMinorT : minorsTateGaussBound p)
    (hEvMin : evalCommutesWithMinors p) (hCA : foxDerivativeEigenvector p) (hCB : eigenvectorLogDerivationEq p)
    (hCC : logDerivationVanishesAtTorsion p) (hCuspOf : cuspRelationsOfParts p) (hBoundOf : firstOrderMinorBoundOfParts p)
    (hD3 : minorsVanishOfKerRank) (hDM : firstOrderMinorIdentityOfKerRank) (hE : divisionAtTorsionPoints p) (hK : augmentationBoundAtTorsionPoints p) : foxDerivProjectionVanishing p :=
  foxDerivProjectionVanishing_of_proj_rank_bound p hP1 hP2 hPin hF
    (hBoundOf hP1 hP2 hRankTw hRank0 hEv0 hMinorT hEvMin (hCuspOf hCA hCB hCC) hD3 hDM hE hK)

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
