import Gln.AnabelianGeometry.Foundations.Valuations.NewtonBounds.NormStatement
import Gln.AnabelianGeometry.Foundations.Valuations.NewtonBounds.Part01

noncomputable section

namespace PadicSections
namespace G
namespace NewtonIdentityNorm

open Finset

variable {K : Type} [NormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
private theorem one_le_norm_prod_of_one_le_norm {ι : Type} (t : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ t, 1 ≤ ‖f i‖) : 1 ≤ ‖∏ i ∈ t, f i‖ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, norm_mul]
    have h1 := hf j (mem_insert_self j t)
    have h2 := ih fun i hi => hf i (mem_insert_of_mem hi)
    nlinarith

theorem newton_bound_field_holds : FinalN K := by
  intro r s r' a b γ ρ ε hr hs hρ1 hργ hex hb hk hfin
  obtain ⟨j0, hj0⟩ := hex
  have hε : 0 ≤ ε := by
    have := hk 0 (Nat.zero_le _)
    exact le_trans (norm_nonneg _) this
  have hr'pos : 0 < r' := lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) j0.isLt) hr
  rcases eq_or_lt_of_le (norm_nonneg (a j0)) with h0 | hρpos
  · rw [← hj0, ← h0, zero_pow (Nat.pos_iff_ne_zero.mp hr'pos), mul_zero] at hfin
    linarith
  rw [hj0] at hρpos
  have hx0 : a j0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hj0; linarith
  set y : K := -(a j0)⁻¹ with hy
  have hny : ‖y‖ = ρ⁻¹ := by rw [hy, norm_neg, norm_inv, hj0]
  have hP0 : ∏ i, (1 + a i * y) = 0 :=
    Finset.prod_eq_zero (mem_univ j0) (by rw [hy, mul_neg, mul_inv_cancel₀ hx0]; ring)
  have hP := NewtonIdentityPowerSums.prod_one_add_mul_eq_sum_esymm_mul_pow r' a y hr
  have hQ := NewtonIdentityPowerSums.prod_one_add_mul_eq_sum_esymm_mul_pow r' b y hs
  set D : K := ∑ k ∈ range (r' + 1),
    ((r'.factorial : ℕ) : K) * (NewtonIdentityPowerSums.es a k - NewtonIdentityPowerSums.es b k) * y ^ k with hD
  have hDQ : D = -(((r'.factorial : ℕ) : K) * ∏ i, (1 + b i * y)) := by
    have : D = ((r'.factorial : ℕ) : K) *
        (∑ k ∈ range (r' + 1), NewtonIdentityPowerSums.es a k * y ^ k
          - ∑ k ∈ range (r' + 1), NewtonIdentityPowerSums.es b k * y ^ k) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [this, ← hP, ← hQ, hP0]
    ring
  have hup : ‖D‖ ≤ ε * ρ⁻¹ ^ r' := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (by positivity) fun k hk' => ?_
    have hkr : k ≤ r' := by rw [mem_range] at hk'; omega
    obtain ⟨A, hA⟩ := Nat.factorial_dvd_factorial hkr
    have ht : ((r'.factorial : ℕ) : K) * (NewtonIdentityPowerSums.es a k - NewtonIdentityPowerSums.es b k) * y ^ k
        = (A : K) * (((k.factorial : ℕ) : K) * (NewtonIdentityPowerSums.es a k - NewtonIdentityPowerSums.es b k)) * y ^ k := by
      rw [hA, Nat.cast_mul]; ring
    rw [ht, norm_mul, norm_mul, norm_pow, hny]
    have h1 := IsUltrametricDist.norm_natCast_le_one K A
    have h2 := hk k hkr
    have h3 : ρ⁻¹ ^ k ≤ ρ⁻¹ ^ r' :=
      pow_le_pow_right₀ (one_le_inv₀ hρpos |>.mpr hρ1) hkr
    have h4 : ‖(A : K)‖ * ‖((k.factorial : ℕ) : K) * (NewtonIdentityPowerSums.es a k - NewtonIdentityPowerSums.es b k)‖ ≤ ε := by
      calc _ ≤ 1 * ε := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = ε := one_mul ε
    exact mul_le_mul h4 h3 (by positivity) hε
  have hQ1 : 1 ≤ ‖∏ i, (1 + b i * y)‖ := by
    refine one_le_norm_prod_of_one_le_norm _ _ fun i _ => ?_
    have hby : 1 < ‖b i * y‖ := by
      rw [norm_mul, hny, ← div_eq_mul_inv, one_lt_div hρpos]
      linarith [hb i]
    have hne : ‖(1 : K)‖ ≠ ‖b i * y‖ := by rw [norm_one]; exact ne_of_lt hby
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne]
    exact le_trans hby.le (le_max_right _ _)
  have hlow : ‖((r'.factorial : ℕ) : K)‖ ≤ ‖D‖ := by
    rw [hDQ, norm_neg, norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) hQ1
  have key := hlow.trans hup
  have hpow : 0 < ρ ^ r' := pow_pos hρpos r'
  have : ‖((r'.factorial : ℕ) : K)‖ * ρ ^ r' ≤ ε := by
    calc _ ≤ ε * ρ⁻¹ ^ r' * ρ ^ r' := mul_le_mul_of_nonneg_right key hpow.le
      _ = ε := by rw [inv_pow, mul_assoc, inv_mul_cancel₀ hpow.ne', mul_one]
  linarith

theorem finalN_holds : FinalN K := newton_bound_field_holds

end NewtonIdentityNorm
end G
end PadicSections
