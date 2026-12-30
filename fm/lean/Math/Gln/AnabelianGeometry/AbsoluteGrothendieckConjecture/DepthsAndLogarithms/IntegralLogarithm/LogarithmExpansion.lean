import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntermediateStatements
namespace AbsoluteGrothendieck.ConfigurationProductFibres.IntegralLogarithm₂
open MvPowerSeries

variable (p : ℕ) [Fact p.Prime]

theorem flog_one_add_eq_neg_smul_subst {h : ℕ} (c : ℕ → ℤ_[p])
    (hc : ∀ d, ((d + 1 : ℕ) : ℤ_[p]) * c d = (p : ℤ_[p]) ^ d)
    (G : MvPowerSeries (Fin h) ℚ_[p]) (hG : constantCoeff G = 0) :
    formalLogarithm p (1 + (p : MvPowerSeries (Fin h) ℚ_[p]) * G) =
      -((p : ℚ_[p]) • ((PowerSeries.mk fun n => if n = 0 then (0 : ℤ_[p]) else
        (-1) ^ n * c (n - 1)).map PadicInt.Coe.ringHom).subst G) := by
  have hpC : (p : MvPowerSeries (Fin h) ℚ_[p]) = C (p : ℚ_[p]) := (map_natCast C p).symm
  have hs : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero hG
  have hs' : PowerSeries.HasSubst ((p : MvPowerSeries (Fin h) ℚ_[p]) * G) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [hG])
  unfold formalLogarithm
  rw [add_sub_cancel_left, ← neg_smul, ← PowerSeries.subst_smul hs]
  ext e
  rw [PowerSeries.coeff_subst hs', PowerSeries.coeff_subst hs]
  refine finsum_congr fun d => ?_
  rw [hpC, mul_pow, ← map_pow, coeff_C_mul, smul_eq_mul, smul_eq_mul, PowerSeries.coeff_smul,
    PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases d with _ | k
  · simp
  · simp only [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel, map_mul, map_pow, map_neg,
      map_one]
    have hy := congrArg PadicInt.Coe.ringHom (hc k)
    rw [map_mul, map_natCast, map_pow, map_natCast] at hy
    have hk : ((k + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [div_mul_eq_mul_div, div_eq_iff hk]
    linear_combination ((-1 : ℚ_[p]) ^ (k + 1) * (p : ℚ_[p]) * coeff e (G ^ (k + 1))) * hy

end AbsoluteGrothendieck.ConfigurationProductFibres.IntegralLogarithm₂
