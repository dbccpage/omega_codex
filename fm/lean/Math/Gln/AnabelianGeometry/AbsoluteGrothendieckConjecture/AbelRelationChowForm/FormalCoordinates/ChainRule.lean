import Mathlib.RingTheory.MvPowerSeries.Substitution
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Log

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries

noncomputable section

variable {σ τ K : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Field K] [CharZero K]

theorem coeff_subst_trunc {a : σ → MvPowerSeries τ K} (ha : ∀ s, constantCoeff (a s) = 0)
    (f : MvPowerSeries σ K) (e : τ →₀ ℕ) (k : ℕ) (hk : e.degree < k) :
    coeff e (subst a f) = coeff e (subst a (truncTotal k f : MvPowerSeries σ K)) := by
  have h1 := congrArg (MvPolynomial.coeff e)
    (truncTotal_subst_eq_truncTotal_truncTotal_subst (k := k) (f := f) ha)
  rw [CompatibilityTheory.MvPowerSeries.coeff_truncTotal _ hk, CompatibilityTheory.MvPowerSeries.coeff_truncTotal _ hk] at h1
  exact h1

theorem pderiv_aeval_mvPowerSeries {a : σ → MvPowerSeries τ K} (i : τ) (q : MvPolynomial σ K) :
    pderiv (R := K) i (MvPolynomial.aeval a q) =
      ∑ s, MvPolynomial.aeval a (MvPolynomial.pderiv s q) * pderiv (R := K) i (a s) := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero]
    exact (pderiv (R := K) i).map_algebraMap r
  | add f g hf hg =>
    simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f n hf =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hf, smul_eq_mul,
      MvPolynomial.pderiv_X, map_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb
        rw [Pi.single_eq_of_ne (Ne.symm hb)]
        simp
      · simp
    · exact Finset.sum_congr rfl fun s _ => by ring

theorem pderiv_subst_chain_rule₃ {a : σ → MvPowerSeries τ K} (ha : ∀ s, constantCoeff (a s) = 0) (i : τ)
    (f : MvPowerSeries σ K) :
    CompatibilityTheory.MvPowerSeries.pderiv (R := K) i (subst a f) = ∑ s, subst a (CompatibilityTheory.MvPowerSeries.pderiv (R := K) s f) * CompatibilityTheory.MvPowerSeries.pderiv (R := K) i (a s) := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  ext e
  set k := e.degree + 2 with hk
  set P : MvPolynomial σ K := truncTotal k f with hP
  have h1 : coeff (e + Finsupp.single i 1) (subst a f) =
      coeff (e + Finsupp.single i 1) (subst a (P : MvPowerSeries σ K)) :=
    coeff_subst_trunc ha f _ k (by rw [map_add, Finsupp.degree_single]; omega)
  rw [coeff_pderiv, h1, ← coeff_pderiv, subst_coe (a := a), pderiv_aeval_mvPowerSeries, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun JL hJL => ?_
  congr 1
  have hJ : JL.1.degree ≤ e.degree := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hJL
    rw [← hJL, map_add]
    omega
  rw [← subst_coe (a := a), coeff_subst_trunc ha _ _ (e.degree + 1) (by omega),
    coeff_subst_trunc ha (CompatibilityTheory.MvPowerSeries.pderiv (R := K) s f) _ (e.degree + 1) (by omega)]
  congr 3
  ext x
  by_cases hx : x.degree < e.degree + 1
  · rw [CompatibilityTheory.MvPowerSeries.coeff_truncTotal _ hx, CompatibilityTheory.MvPowerSeries.coeff_truncTotal _ hx, CompatibilityTheory.MvPolynomial.coeff_coe,
      CompatibilityTheory.MvPolynomial.coeff_pderiv, coeff_pderiv, hP, CompatibilityTheory.MvPowerSeries.coeff_truncTotal]
    rw [map_add, Finsupp.degree_single]; omega
  · rw [CompatibilityTheory.MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hx), CompatibilityTheory.MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hx)]

theorem coeff_pow_eq_zero_of_degree_lt₂ {φ : MvPowerSeries τ K} (hφ : constantCoeff φ = 0)
    {e : τ →₀ ℕ} {n : ℕ} (h : e.degree < n) : coeff e (φ ^ n) = 0 := by
  apply coeff_of_lt_order
  exact lt_of_lt_of_le (by exact_mod_cast h) (le_order_pow_of_constantCoeff_eq_zero n hφ)

theorem pderiv_powerSeries_subst_chain_rule (i : τ) (f : PowerSeries K) {a : MvPowerSeries τ K}
    (ha : constantCoeff a = 0) :
    pderiv (R := K) i (PowerSeries.subst a f) =
      PowerSeries.subst a (PowerSeries.derivative (R := K) f) * pderiv (R := K) i a := by
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
  ext e
  have hpoly : ∀ q : Polynomial K, pderiv (R := K) i (PowerSeries.subst a (q : PowerSeries K)) =
      PowerSeries.subst a (PowerSeries.derivative (R := K) (q : PowerSeries K)) * pderiv (R := K) i a := by
    intro q
    rw [PowerSeries.subst_coe hs, PowerSeries.derivative_coe, PowerSeries.subst_coe hs,
      Derivation.comp_aeval_eq, smul_eq_mul]
  have h1 : coeff (e + Finsupp.single i 1) (PowerSeries.subst a f) =
      coeff (e + Finsupp.single i 1)
        (PowerSeries.subst a (PowerSeries.trunc (e.degree + 2) f : PowerSeries K)) := by
    rw [PowerSeries.coeff_subst hs, PowerSeries.coeff_subst hs]
    refine finsum_congr fun n => ?_
    by_cases hn : n < e.degree + 2
    · rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hn]
    · have h0 : coeff (e + Finsupp.single i 1) (a ^ n) = 0 := by
        apply coeff_pow_eq_zero_of_degree_lt₂ ha
        rw [map_add, Finsupp.degree_single]
        omega
      rw [h0, smul_zero, smul_zero]
  rw [coeff_pderiv, h1, ← coeff_pderiv, hpoly, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun JL hJL => ?_
  congr 1
  rw [PowerSeries.coeff_subst hs, PowerSeries.coeff_subst hs]
  refine finsum_congr fun n => ?_
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
  by_cases hn : n + 1 < e.degree + 2
  · rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hn]
  · have hJ : JL.1.degree ≤ e.degree := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hJL
      rw [← hJL, map_add]
      omega
    have h0 : coeff JL.1 (a ^ n) = 0 := coeff_pow_eq_zero_of_degree_lt₂ ha (by omega)
    rw [h0, smul_zero, smul_zero]

theorem sum_mul_pderiv_subst_chain_rule {a : σ → MvPowerSeries τ K} (ha : ∀ s, constantCoeff (a s) = 0)
    (g : τ → MvPowerSeries τ K) (f : MvPowerSeries σ K) :
    ∑ i, g i * pderiv (R := K) i (subst a f) = ∑ s, subst a (pderiv (R := K) s f) * ∑ i, g i * pderiv (R := K) i (a s) := by
  simp_rw [pderiv_subst_chain_rule₃ ha, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
