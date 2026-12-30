import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.EvaluationSummable

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.B

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem smul_evalRescaledVector_eq_tsum {h R n : ℕ} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {c : ℂ_[p]}
    {z : Fin h → ℂ_[p]} (hzc : ∀ k, ‖z k / c‖ ≤ 1) (hz : isLevelTorsionPoint p n z) {σ : padicInertiaSubgroup p}
    (hσ : isTrivialModPow p a n σ) {v : Fin R × (Fin h →₀ ℕ) → ℂ_[p]} (hv : tendstoZeroCofinite p v)
    (j : Fin R) :
    σ • evalRescaledVector p c z v j = ∑' M : Fin h →₀ ℕ, σ • v (j, M) * ∏ k, (z k / σ • c) ^ M k := by
  set ψ := MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ with hψ
  have hψc : Continuous ψ :=
    (AddMonoidHomClass.isometry_of_norm ψ fun x => AbsoluteGrothendieck.SenDataFromTilt.Claim.norm_baseGaloisGroup_smul p σ x).continuous
  have e := (evalRescaledVector_summable c z hzc hv j).map_tsum ψ hψc
  have e0 : σ • evalRescaledVector p c z v j = ψ (evalRescaledVector p c z v j) := rfl
  rw [e0]
  unfold evalRescaledVector
  rw [e]
  refine tsum_congr fun M => ?_
  rw [map_mul, map_prod]
  refine congrArg _ (Finset.prod_congr rfl fun k _ => ?_)
  rw [map_pow, map_div₀]
  show (σ • z k / σ • c) ^ M k = _
  rw [smul_torsionPoint_eq_of_isTrivialModPow hz hσ k]

theorem evalRescaledVector_semilinearMatrixAction {h R n : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) {c : ℂ_[p]} {z : Fin h → ℂ_[p]}
    (hc : c ≠ 0) (hc1 : ‖c‖ < 1) (hzc : ∀ k, ‖z k‖ ≤ ‖c‖) (hz : isLevelTorsionPoint p n z)
    {σ : padicInertiaSubgroup p} (hσ : isTrivialModPow p a n σ) {v : Fin R × (Fin h →₀ ℕ) → ℂ_[p]}
    (hv : tendstoZeroCofinite p v) :
    evalRescaledVector p c z (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v) =
      fun i => ∑ j, fibreMatrix p U z σ i j * σ • evalRescaledVector p c z v j := by
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hzc' : ∀ k, ‖z k / c‖ ≤ 1 := fun k => by
    rw [norm_div]; exact div_le_one_of_le₀ (hzc k) (norm_nonneg c)
  funext i
  have hA : evalRescaledVector p c z (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v) i =
      ∑' L, ∑' x, doubleSeriesTerm a U c z σ v i L x := by
    unfold evalRescaledVector semilinearMatrixAction
    refine tsum_congr fun L => ?_
    rw [← tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [prod_div_pow_eq_mul_inv_pow_degree c z L]
    unfold twistedSubstMatrix doubleSeriesTerm
    have hcL : c ^ L.degree * (c ^ L.degree)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hc)
    have key : ∀ A B C D E : ℂ_[p], E * E⁻¹ = 1 →
        E * B * A * C * (D * E⁻¹) = A * D * (C * B) := by
      intro A B C D E hE
      linear_combination (A * D * C * B) * hE
    exact key _ _ _ _ _ hcL
  have hS := doubleSeriesTerm_summable a U σ hv i hc hc1 hzc
  rw [hA, ← hS.tsum_comm]
  have hC : ∀ x : Fin R × (Fin h →₀ ℕ), ∑' L, doubleSeriesTerm a U c z σ v i L x =
      σ • v x * ((σ • c) ^ x.2.degree)⁻¹ * (fibreMatrix p U z σ i x.1 * ∏ k, z k ^ x.2 k) := by
    intro x
    unfold doubleSeriesTerm
    rw [tsum_mul_right, tsum_coeff_mul_prod_pow_eq_fibreMatrix_mul U hz hσ i x.1 x.2, mul_comm]
  have hF : Summable fun x : Fin R × (Fin h →₀ ℕ) =>
      σ • v x * ((σ • c) ^ x.2.degree)⁻¹ * (fibreMatrix p U z σ i x.1 * ∏ k, z k ^ x.2 k) := by
    have := hS.prod_symm.prod
    refine this.congr fun x => ?_
    rw [← hC x]
    rfl
  rw [tsum_congr hC, hF.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_evalRescaledVector_eq_tsum hzc' hz hσ hv j, ← tsum_mul_left]
  refine tsum_congr fun M => ?_
  rw [prod_div_pow_eq_mul_inv_pow_degree (σ • c) z M]
  ring

theorem evalEquivariantAtTorsion_proof : evalEquivariantAtTorsion p := by
  intro hp3 h R H a U n z _hMod hz
  have hc := sharpRootEpsilonSubOne_ne p hp3 n
  have hcn := sharpRootEpsilonSubOne_norm p hp3 n
  have hc1 : ‖sharpRootEpsilonSubOne p (by omega) n‖ < 1 := by rw [hcn]; exact torsionRadius_lt_one n
  have hzc : ∀ k, ‖z k‖ ≤ ‖sharpRootEpsilonSubOne p (by omega) n‖ := fun k => by
    rw [hcn]; exact torsion_norm_le_levelRadius_of_one_add_pow_eq_one p n (z k) (hz k)
  have hzc' : ∀ k, ‖z k / sharpRootEpsilonSubOne p (by omega) n‖ ≤ 1 := fun k => by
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
