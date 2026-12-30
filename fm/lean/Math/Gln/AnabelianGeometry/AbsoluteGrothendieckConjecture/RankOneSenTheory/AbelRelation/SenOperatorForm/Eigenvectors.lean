import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.SenOperatorForm.EulerCommutation

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem one_add_X_pow_sub_one_eq_geom_sum_mul {R : Type*} [CommRing R] {h : ℕ} (s : Fin h) :
    ((1 + X s) ^ p - 1 : MvPowerSeries (Fin h) R) =
      (∑ k ∈ Finset.range p, (1 + X s) ^ k) * X s := by
  have := geom_sum_mul (1 + X s : MvPowerSeries (Fin h) R) p
  rw [add_sub_cancel_left] at this
  exact this.symm

theorem prod_pow_eq_prod_geom_sum_mul_monomial {R : Type*} [CommRing R] {h : ℕ} (d : Fin h →₀ ℕ) :
    (d.prod fun s e => ((1 + X s) ^ p - 1 : MvPowerSeries (Fin h) R) ^ e) =
      (d.prod fun s e => (∑ k ∈ Finset.range p, (1 + X s : MvPowerSeries (Fin h) R) ^ k) ^ e) *
        monomial d 1 := by
  rw [MvPowerSeries.monomial_one_eq, ← Finsupp.prod_mul]
  congr 1
  funext s e
  rw [one_add_X_pow_sub_one_eq_geom_sum_mul, mul_pow]

theorem constantCoeff_prod_geom_sum_pow {R : Type*} [CommRing R] {h : ℕ} (d : Fin h →₀ ℕ) :
    constantCoeff (d.prod fun s e =>
      (∑ k ∈ Finset.range p, (1 + X s : MvPowerSeries (Fin h) R) ^ k) ^ e) = (p : R) ^ d.degree := by
  rw [map_finsuppProd]
  simp only [map_pow, map_sum, map_add, map_one, constantCoeff_X, add_zero, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  rfl

theorem coeff_mulPPullback_lowest_degree {R : Type*} [CommRing R] {h : ℕ} (g : MvPowerSeries (Fin h) R) (n : ℕ)
    (hg : ∀ d' : Fin h →₀ ℕ, d'.degree < n → coeff d' g = 0) (d : Fin h →₀ ℕ) (hd : d.degree = n) :
    coeff d (mulPPullback p R g) = (p : R) ^ n * coeff d g := by
  classical
  unfold mulPPullback
  rw [coeff_subst (hasSubst_one_add_X_pow_sub_one p R h), finsum_eq_single _ d]
  · rw [prod_pow_eq_prod_geom_sum_mul_monomial, coeff_mul_monomial, if_pos le_rfl, tsub_self,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_prod_geom_sum_pow, smul_eq_mul, hd, mul_one, mul_comm]
  · intro d' hd'
    by_cases hlt : d'.degree < n
    · rw [hg d' hlt, zero_smul]
    · rw [prod_pow_eq_prod_geom_sum_mul_monomial, coeff_mul_monomial, if_neg, smul_zero]
      intro hle
      apply hd'
      have h1 := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
      rw [map_add] at h1
      have h2 : (d - d').degree = 0 := by omega
      have h3 := (Finsupp.degree_eq_zero_iff _).mp h2
      exact le_antisymm hle (tsub_eq_zero_iff_le.mp h3)

variable (p) in
theorem mulPEigenIsLog_holds : mulPEigenIsLog p := by
  intro h f hf
  classical
  have hp1 : (1 : ℕ) < p := (Fact.out : p.Prime).one_lt
  set g : padicComplexPowerSeries p h := f - ∑ i, C (coeff (Finsupp.single i 1) f) * logOneAddX₂ p i with hg_def
  have hpg : mulPPullbackCp p g = C (p : ℂ_[p]) * g := by
    rw [hg_def, mulPPullbackCp, mulPPullback_sub, mulPPullback_sum, ← mulPPullbackCp, hf, mul_sub,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulPPullback_C_mul, ← mulPPullbackCp, mulPPullbackCp_log]
    ring
  have hf0 : constantCoeff f = 0 := by
    have := congrArg constantCoeff hf
    rw [mulPPullbackCp, mulPPullback_const, map_mul, constantCoeff_C] at this
    have hne : (p : ℂ_[p]) - 1 ≠ 0 := by
      have : ((p - 1 : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rwa [Nat.cast_sub hp1.le, Nat.cast_one] at this
    have h2 : ((p : ℂ_[p]) - 1) * constantCoeff f = 0 := by linear_combination -this
    exact (mul_eq_zero.mp h2).resolve_left hne
  have hall : ∀ n : ℕ, ∀ d : Fin h →₀ ℕ, d.degree = n → coeff d g = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hd
      rcases Nat.lt_or_ge n 2 with h2 | h2
      · rcases Nat.lt_or_ge n 1 with h1 | h1
        · have : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
          subst this
          rw [coeff_zero_eq_constantCoeff_apply, hg_def, map_sub, hf0, map_sum]
          simp [constantCoeff_log_one_add_X]
        · obtain ⟨m, rfl⟩ := exists_eq_single_of_degree_eq_one₂ (show d.degree = 1 by omega)
          rw [hg_def, map_sub, map_sum]
          simp only [coeff_C_mul, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.coeff_single_log_one_add_X, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
      · have hlow := coeff_mulPPullback_lowest_degree (p := p) g n (fun d' hd' => ih _ hd' d' rfl) d hd
        rw [← mulPPullbackCp, hpg, coeff_C_mul] at hlow
        have hne : (p : ℂ_[p]) ^ n - p ≠ 0 := by
          have hlt : p < p ^ n := by
            calc p = p ^ 1 := (pow_one p).symm
              _ < p ^ n := Nat.pow_lt_pow_right hp1 (by omega)
          have : ((p ^ n - p : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rwa [Nat.cast_sub hlt.le, Nat.cast_pow] at this
        have h3 : ((p : ℂ_[p]) ^ n - p) * coeff d g = 0 := by linear_combination -hlow
        exact (mul_eq_zero.mp h3).resolve_left hne
  have hg0 : g = 0 := by
    ext d
    rw [hall d.degree d rfl, map_zero]
  rw [hg_def, sub_eq_zero] at hg0
  exact hg0

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
