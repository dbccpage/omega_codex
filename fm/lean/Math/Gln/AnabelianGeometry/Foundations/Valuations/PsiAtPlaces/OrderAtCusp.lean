import Gln.AnabelianGeometry.Foundations.Valuations.PsiAtPlaces.IntegralClosure

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open FrobeniusLevelData WithZero

variable {X : FrobeniusLevelData}

theorem reduced_unit_ne_zero (j : Fin X.t) : X.hb j ≠ 0 := by
  intro h
  have e : X.red ((X.h j : X.A) * ((X.h j)⁻¹ : X.Aˣ)) = 1 := by rw [Units.mul_inv, map_one]
  rw [map_mul] at e
  unfold FrobeniusLevelData.hb at h
  rw [h, zero_mul] at e
  exact zero_ne_one e

theorem hpow_ne_zero (x0 : Fin X.t → ℕ) : X.hpow x0 ≠ 0 := by
  unfold FrobeniusLevelData.hpow
  exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (reduced_unit_ne_zero j)

theorem red_prod_eq_hpow_pow (x0 : Fin X.t → ℕ) :
    X.red (∏ j, X.H j ^ (Function.update x0 X.ist (x0 X.ist)) j) =
      X.hpow x0 ^ (X.q ^ (X.κ - 1)) := by
  rw [Function.update_eq_self, map_prod]
  unfold FrobeniusLevelData.hpow FrobeniusLevelData.H FrobeniusLevelData.hb
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, map_pow, ← pow_mul, ← pow_mul, mul_comm]

theorem red_prod_ne_zero (x0 : Fin X.t → ℕ) :
    X.red (∏ j, X.H j ^ (Function.update x0 X.ist (x0 X.ist)) j) ≠ 0 := by
  rw [red_prod_eq_hpow_pow]; exact pow_ne_zero _ (hpow_ne_zero x0)

theorem pow_sub_one_dvd_of_dvd_mul_pow_mul (q : ℤ) (n k : ℕ) (hn : 1 ≤ n) (oh : ℤ)
    (h : q ^ n - 1 ∣ (q - 1) * (q ^ k * oh)) : q ^ n - 1 ∣ (q - 1) * oh := by
  have hc : IsCoprime (q ^ n - 1) q := by
    refine ⟨-1, q ^ (n - 1), ?_⟩
    have : q ^ n = q ^ (n - 1) * q := by rw [← pow_succ]; congr 1; omega
    rw [this]; ring
  have hc2 : IsCoprime (q ^ n - 1) (q ^ k) := hc.pow_right
  have e : (q - 1) * (q ^ k * oh) = ((q - 1) * oh) * q ^ k := by ring
  rw [e] at h
  exact hc2.dvd_of_dvd_mul_right h

theorem not_pow_sub_one_dvd_mul_order_at_cusp (w : Valuation X.K ℤᵐ⁰) {t : X.K} (ht : w t = exp (-1)) (x0 : Fin X.t → ℕ)
    (n0 : ℕ) (hn0 : 1 ≤ n0)
    (hgood : ∀ u : X.K, w (X.hpow x0 ^ (X.q - 1) / u ^ (X.q ^ n0 - 1)) ≠ 1)
    (og : ℤ) (hog : w (X.red (∏ j, X.H j ^ (Function.update x0 X.ist (x0 X.ist)) j)) = exp (-og))
    (h : (X.q : ℤ) ^ n0 - 1 ∣ ((X.q : ℤ) - 1) * og) : False := by
  have hq1 : 1 ≤ X.q := frobenius_exponent_pos
  have hw0 : w (X.hpow x0) ≠ 0 := (Valuation.ne_zero_iff w).2 (hpow_ne_zero x0)
  set oh := -(log (w (X.hpow x0)))
  have hwh : w (X.hpow x0) = exp (-oh) := by rw [neg_neg]; exact (exp_log hw0).symm
  rw [red_prod_eq_hpow_pow, map_pow, hwh, ← exp_nsmul, exp_inj, nsmul_eq_mul] at hog
  have hog' : og = (X.q : ℤ) ^ (X.κ - 1) * oh := by push_cast at hog; linarith
  rw [hog'] at h
  obtain ⟨mm, hmm⟩ := pow_sub_one_dvd_of_dvd_mul_pow_mul (X.q : ℤ) n0 (X.κ - 1) hn0 oh h
  apply hgood (t ^ mm)
  have hR1 : 1 ≤ X.q ^ n0 := Nat.one_le_pow _ _ hq1
  rw [map_div₀, map_pow, map_pow, hwh, map_zpow₀, ht, ← exp_nsmul, ← exp_zsmul, ← exp_nsmul,
    ← exp_sub, exp_eq_one, nsmul_eq_mul, nsmul_eq_mul, smul_eq_mul]
  push_cast [Nat.cast_sub hq1, Nat.cast_sub hR1]
  linear_combination (-1 : ℤ) * hmm

end Hzk
end G
end PadicSections
