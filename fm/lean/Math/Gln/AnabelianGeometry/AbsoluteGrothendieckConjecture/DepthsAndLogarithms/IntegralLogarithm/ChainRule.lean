import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
namespace AbsoluteGrothendieck.ConfigurationProductFibres.IntegralLogarithm₂
open MvPowerSeries

variable {σ R : Type*} [CommRing R]

theorem lm_coeff_pow_eq_zero {a : MvPowerSeries σ R} (ha : constantCoeff a = 0)
    {e : σ →₀ ℕ} {d : ℕ} (hd : e.degree < d) : coeff e (a ^ d) = 0 := by
  apply coeff_of_lt_order
  exact lt_of_lt_of_le (by exact_mod_cast hd) (le_order_pow_of_constantCoeff_eq_zero d ha)

theorem lm_coeff_subst_congr {a : MvPowerSeries σ R} (ha : constantCoeff a = 0)
    {F G : PowerSeries R} (e : σ →₀ ℕ)
    (h : ∀ d ≤ e.degree, PowerSeries.coeff d F = PowerSeries.coeff d G) :
    coeff e (F.subst a) = coeff e (G.subst a) := by
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
  rw [PowerSeries.coeff_subst hs, PowerSeries.coeff_subst hs]
  refine finsum_congr fun d => ?_
  by_cases hd : d ≤ e.degree
  · rw [h d hd]
  · rw [lm_coeff_pow_eq_zero ha (not_le.mp hd)]; simp

theorem lm_pderiv_subst_coe {a : MvPowerSeries σ R} (ha : constantCoeff a = 0) (i : σ)
    (P : Polynomial R) :
    pderiv (R := R) i ((P : PowerSeries R).subst a) =
      (CompatibilityTheory.PowerSeries.derivative R (P : PowerSeries R)).subst a * pderiv (R := R) i a := by
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
  rw [PowerSeries.derivative_coe, PowerSeries.subst_coe hs, PowerSeries.subst_coe hs,
    Derivation.map_aeval, smul_eq_mul]

theorem lm_pderiv_subst {a : MvPowerSeries σ R} (ha : constantCoeff a = 0) (i : σ)
    (F : PowerSeries R) :
    pderiv (R := R) i (F.subst a) = (CompatibilityTheory.PowerSeries.derivative R F).subst a * pderiv (R := R) i a := by
  classical
  ext n
  set m := n.degree + 2
  have h1 : coeff n (pderiv (R := R) i (F.subst a)) =
      coeff n (pderiv (R := R) i (((PowerSeries.trunc m F : Polynomial R) : PowerSeries R).subst a)) := by
    rw [coeff_pderiv, coeff_pderiv]
    congr 1
    apply lm_coeff_subst_congr ha
    intro d hd
    have : d < m := by
      have : (n + Finsupp.single i 1).degree = n.degree + 1 := by
        simp [map_add, Finsupp.degree_single]
      omega
    rw [PowerSeries.coeff_coe_trunc_of_lt this]
  rw [h1, lm_pderiv_subst_coe ha, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  congr 1
  apply lm_coeff_subst_congr ha
  intro d hd
  have hx1 : x.1.degree ≤ n.degree := by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [← this, map_add]; omega
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
    PowerSeries.coeff_coe_trunc_of_lt (by omega)]

end AbsoluteGrothendieck.ConfigurationProductFibres.IntegralLogarithm₂
