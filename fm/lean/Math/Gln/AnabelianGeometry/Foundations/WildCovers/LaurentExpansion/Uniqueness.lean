import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.PowerSeries

universe u

namespace PadicSections
namespace Y

open B Polynomial

variable {K' F : Type u} [Field K'] [Field F] [Algebra K' F]

theorem Ps2_trunc_low {s s' : PowerSeries K'} {k : ℕ}
    (ih : ∀ j < k, PowerSeries.coeff j s = PowerSeries.coeff j s') :
    PowerSeries.trunc (k + 1) s - PowerSeries.trunc (k + 1) s' =
      monomial k (PowerSeries.coeff k s - PowerSeries.coeff k s') := by
  ext m
  rw [coeff_sub, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, coeff_monomial]
  by_cases hm : m < k
  · rw [if_pos (by omega), if_pos (by omega), ih m hm, sub_self, if_neg (by omega)]
  · by_cases hk : m = k
    · subst hk; rw [if_pos (by omega), if_pos (by omega), if_pos rfl]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_zero]

theorem Ps2_uniq (Q : HPlace K' F) {t : F} (ht : IsUnif Q t) (ht0 : t ≠ 0)
    {f : F} {s s' : PowerSeries K'} (h : SeriesApproximatesAtPlace Q t f s)
    (h' : SeriesApproximatesAtPlace Q t f s') : s = s' := by
  have hvt : Q.1.valuation t ≠ 0 := by rwa [ne_eq, map_eq_zero]
  have key : ∀ k, PowerSeries.coeff k s = PowerSeries.coeff k s' := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      obtain ⟨r, hr, e⟩ := h (k + 1)
      obtain ⟨r', hr', e'⟩ := h' (k + 1)
      have h1 : aeval t (PowerSeries.trunc (k + 1) s - PowerSeries.trunc (k + 1) s') =
          t ^ (k + 1) * (r' - r) := by
        rw [map_sub]; linear_combination e' - e
      rw [Ps2_trunc_low ih, aeval_monomial] at h1
      by_contra hne
      have hc : PowerSeries.coeff k s - PowerSeries.coeff k s' ≠ 0 := sub_ne_zero.2 hne
      have h2 := congrArg Q.1.valuation h1
      rw [map_mul, map_mul, PadicSections.K.PlaceChartPoint.cval Q _ hc, one_mul, map_pow, map_pow, pow_succ] at h2
      have h3 : Q.1.valuation (r' - r) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hr' hr)
      have h4 : Q.1.valuation t ^ k ≤ Q.1.valuation t ^ k * Q.1.valuation t := by
        calc Q.1.valuation t ^ k = Q.1.valuation t ^ k * Q.1.valuation t * Q.1.valuation (r' - r) :=
              h2
          _ ≤ Q.1.valuation t ^ k * Q.1.valuation t * 1 := mul_le_mul_right h3 _
          _ = _ := mul_one _
      have h5 : 1 ≤ Q.1.valuation t := by
        have hpk : Q.1.valuation t ^ k ≠ 0 := pow_ne_zero _ hvt
        calc (1 : Q.1.ValueGroup) = (Q.1.valuation t ^ k)⁻¹ * Q.1.valuation t ^ k :=
              (inv_mul_cancel₀ hpk).symm
          _ ≤ (Q.1.valuation t ^ k)⁻¹ * (Q.1.valuation t ^ k * Q.1.valuation t) :=
              mul_le_mul_right h4 _
          _ = Q.1.valuation t := by rw [← mul_assoc, inv_mul_cancel₀ hpk, one_mul]
      exact absurd ht.1 (not_lt.2 h5)
  ext k
  exact key k

end Y
end PadicSections
