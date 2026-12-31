import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.EvaluationEquivariant
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.GaussNormBound

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.B
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ MvPowerSeries Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem evalEquivariantAtTorsion_proof_atEveryPrime : evalEquivariantAtTorsionAtEveryPrime p := by
  intro hp3 h R H a U n z _hMod hz
  have hc := sharpRootEpsilonSubOne_ne_atEveryPrime p hp3 n
  have hcn := sharpRootEpsilonSubOne_norm_atEveryPrime p hp3 n
  have hc1 : ‖sharpRootEpsilonSubOneAtEveryPrime p (by omega) n‖ < 1 := by rw [hcn]; exact torsionRadius_lt_one n
  have hzc : ∀ k, ‖z k‖ ≤ ‖sharpRootEpsilonSubOneAtEveryPrime p (by omega) n‖ := fun k => by
    rw [hcn]; exact torsion_norm_le_levelRadius_of_one_add_pow_eq_one p n (z k) (hz k)
  have hzc' : ∀ k, ‖z k / sharpRootEpsilonSubOneAtEveryPrime p (by omega) n‖ ≤ 1 := fun k => by
    rw [norm_div]; exact div_le_one_of_le₀ (hzc k) (norm_nonneg _)
  refine ⟨fun v hv i => ?_, fun σ _hσH hσ v hv => ?_⟩
  · obtain ⟨C, -, hC⟩ := AbsoluteGrothendieck.SenDataFromTilt.Claim.c0_bdd hv
    unfold evalRescaledVector
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (Real.iSup_nonneg fun _ => norm_nonneg _) fun M => ?_
    exact (evalRescaledVector_term_le _ z hzc' v i M).trans (AbsoluteGrothendieck.SenDataFromTilt.Claim.norm_apply_le_vectorSupNorm hC (i, M))
  · exact evalRescaledVector_semilinearMatrixAction a U hc hc1 hzc hz hσ hv

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.B
