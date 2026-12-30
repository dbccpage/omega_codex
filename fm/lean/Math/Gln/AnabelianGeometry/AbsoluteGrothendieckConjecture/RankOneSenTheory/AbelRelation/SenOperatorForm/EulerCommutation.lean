import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.SenOperatorForm.ChainRule

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem mulPPullback_sum {R : Type*} [CommRing R] {h : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries (Fin h) R) :
    mulPPullback p R (∑ i ∈ s, f i) = ∑ i ∈ s, mulPPullback p R (f i) := by
  unfold mulPPullback
  rw [← coe_substAlgHom (hasSubst_one_add_X_pow_sub_one p R h), map_sum]

theorem mulPPullback_X {R : Type*} [CommRing R] {h : ℕ} (i : Fin h) :
    mulPPullback p R (X i : MvPowerSeries (Fin h) R) = (1 + X i) ^ p - 1 := by
  unfold mulPPullback
  rw [subst_X (hasSubst_one_add_X_pow_sub_one p R h)]

theorem mulPPullback_oneX {R : Type*} [CommRing R] {h : ℕ} (i : Fin h) :
    mulPPullback p R (1 + X i : MvPowerSeries (Fin h) R) = (1 + X i) ^ p := by
  rw [mulPPullback_add, mulPPullback_one, mulPPullback_X]
  ring

theorem pow_prime_pred_mul_self {R : Type*} [CommRing R] (Y : R) : Y ^ (p - 1) * Y = Y ^ p := by
  rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le]

theorem mulPPullbackCp_log {h : ℕ} (i : Fin h) :
    mulPPullbackCp p (logOneAddX₂ p i) = C (p : ℂ_[p]) * logOneAddX₂ p i := by
  apply pderiv.ext
  · intro k
    rw [mulPPullbackCp, pderiv_mulPPullback_chain_rule, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
    by_cases hki : k = i
    · subst hki
      have hs := AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.one_add_X_mul_pderiv_log_self (p := p) k
      set D := pderiv (R := ℂ_[p]) k (logOneAddX₂ p k) with hD
      have hpp : (1 + X k) ^ p * mulPPullback p ℂ_[p] D = 1 := by
        have := congrArg (mulPPullback p ℂ_[p]) hs
        rwa [mulPPullback_mul, mulPPullback_oneX, mulPPullback_one] at this
      calc C (p : ℂ_[p]) * (1 + X k) ^ (p - 1) * mulPPullback p ℂ_[p] D
          = C (p : ℂ_[p]) * (1 + X k) ^ (p - 1) * mulPPullback p ℂ_[p] D * ((1 + X k) * D) := by
            rw [hs, mul_one]
        _ = C (p : ℂ_[p]) * ((1 + X k) ^ (p - 1) * (1 + X k)) * mulPPullback p ℂ_[p] D * D := by ring
        _ = C (p : ℂ_[p]) * ((1 + X k) ^ p * mulPPullback p ℂ_[p] D) * D := by
            rw [pow_prime_pred_mul_self]; ring
        _ = C (p : ℂ_[p]) * D := by rw [hpp, mul_one]
    · rw [AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.pderiv_log_one_add_X_of_ne i k hki, mulPPullback_zero]
      ring
  · rw [mulPPullbackCp, mulPPullback_const, map_mul, constantCoeff_log_one_add_X, mul_zero]

variable (p) in
theorem euler_comm_mulPPullback : eulerCommutesMulP p := by
  intro d e act c up th uu hHT hlog f
  have hth : ∀ j, mulPPullback p ℂ_[p] (th j) = C (p : ℂ_[p]) * th j := by
    intro j
    rw [AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.th_eq_logCoordinate_castAdd hHT hlog j, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.invMatrixLogCoordinate, mulPPullback_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulPPullback_C_mul, ← mulPPullbackCp, mulPPullbackCp_log]
    ring
  unfold senDerivation₂
  simp only [mulPPullbackCp]
  rw [mulPPullback_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_mulPPullback_chain_rule, mulPPullback_mul, mulPPullback_mul, mulPPullback_oneX, mulPPullback_sum]
  have hQ : ∑ j, mulPPullback p ℂ_[p] (C (c j (Pi.single i 1)) * th j) =
      C (p : ℂ_[p]) * ∑ j, C (c j (Pi.single i 1)) * th j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulPPullback_C_mul, hth]
    ring
  rw [hQ, ← pow_prime_pred_mul_self (p := p) (1 + X i)]
  ring

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
