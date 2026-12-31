import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.CommutesWithSubstitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Logarithm.Values
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntegralLogarithm.LogarithmExpansion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntegralLogarithm.Coefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntegralLogarithm.ChainRule
namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.ConfigurationProductFibres MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem seriesFrobenius_map_eq_frob {h : ℕ} (c : padicIntMvPowerSeries p h) :
    (seriesFrobenius p c).map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) =
      frob p (c.map PadicInt.Coe.ringHom) := by
  have e : (fun i : Fin h => onePlusXPadicPow p i (p : ℤ_[p]) - 1) = fun i => (1 + X i) ^ p - 1 :=
    funext fun i => by rw [binomialPower_natCast_eq_pow]
  unfold seriesFrobenius
  rw [e, IntegralLogarithm₂.map_subst_eq_frobenius_map]

theorem isIntegralLogarithm_of_isFrobeniusLog {h : ℕ} {c ν : padicIntMvPowerSeries p h} (hc : constantCoeff c = 1) (h1 : isFrobeniusLog p c ν) :
    IsIntegralLogarithm p c ν := by
  obtain ⟨y, hy, hr⟩ := h1
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hy0 : constantCoeff y = 0 := by
    have := congrArg constantCoeff hy
    rw [map_pow, hc, one_pow, map_mul, const_frob, hc, one_mul, map_add, map_one, map_mul,
      constantCoeff_C] at this
    have h2 : (p : ℤ_[p]) * constantCoeff y = 0 := by linear_combination -this
    exact (mul_eq_zero.1 h2).resolve_left hp0
  set φ : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom with hφ
  set F := c.map φ with hF
  set Y := y.map φ with hY
  have hF1 : constantCoeff F = 1 := constantCoeff_map_padicInt_coe_eq_one hc
  have hY0 : constantCoeff Y = 0 := by rw [hY, constantCoeff_map, hy0, map_zero]
  have hyQ : F ^ p = frob p F * (1 + (p : MvPowerSeries (Fin h) ℚ_[p]) * Y) := by
    have := congrArg (MvPowerSeries.map φ) hy
    rw [map_pow, map_mul, seriesFrobenius_map_eq_frob, map_add, map_one, map_mul, map_C, map_natCast] at this
    rw [show (p : MvPowerSeries (Fin h) ℚ_[p]) = C (p : ℚ_[p]) from (map_natCast C p).symm]
    exact this
  choose cc hcc using IntegralLogarithm₂.exists_succ_mul_eq_prime_pow p
  have hlog := IntegralLogarithm₂.flog_one_add_eq_neg_smul_subst p cc hcc Y hY0
  have hmain : (p : ℚ_[p]) • formalLogarithm p F - formalLogarithm p (frob p F) =
      formalLogarithm p (1 + (p : MvPowerSeries (Fin h) ℚ_[p]) * Y) := by
    rw [← IntegralLogarithm₂.flog_pow_eq_smul p F hF1 p, hyQ, IntegralLogarithm₂.lm_main p h _ _ (by rw [IntegralLogarithm₂.constantCoeff_frob, hF1])
      (by simp [hY0])]
    abel
  unfold IsIntegralLogarithm
  rw [← hF, hmain, hlog, ← smul_neg]
  congr 1
  ext e
  have hs : PowerSeries.HasSubst Y := PowerSeries.HasSubst.of_constantCoeff_zero hY0
  rw [coeff_map, map_neg, PowerSeries.coeff_subst hs]
  show ((coeff e ν : ℤ_[p]) : ℚ_[p]) = _
  rw [hr e]
  set N := Finsupp.degree e + 1 with hN
  have hz : ∀ n, N < n + 1 → coeff e (Y ^ n) = 0 := fun n hn =>
    IntegralLogarithm₂.lm_coeff_pow_eq_zero hY0 (by omega)
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (N + 1)) _ (fun n hn => by
      by_contra hn'
      simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hn'
      exact hn (by simp [hz n (by omega)])),
    tsum_eq_sum (s := Finset.range N) (fun k hk => by
      simp only [Finset.mem_range, not_lt] at hk
      rw [IntegralLogarithm₂.lm_coeff_pow_eq_zero hy0 (by omega)]
      simp)]
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  simp only [↓reduceIte, map_zero, zero_smul, add_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel, ← map_pow, coeff_map, smul_eq_mul]
  have hk := congrArg φ (hcc k)
  rw [map_mul, map_natCast, map_pow, map_natCast] at hk
  have hk0 : ((k + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hc' : φ (cc k) = (p : ℚ_[p]) ^ k / ((k : ℚ_[p]) + 1) := by
    rw [eq_div_iff (by exact_mod_cast hk0), mul_comm]
    exact_mod_cast hk
  have hco : ∀ x : ℤ_[p], PadicInt.Coe.ringHom x = (x : ℚ_[p]) := fun _ => rfl
  simp only [hφ, map_mul, map_pow, map_neg, map_one] at hc' ⊢
  rw [hc']
  simp only [hco]
  ring

end
end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
