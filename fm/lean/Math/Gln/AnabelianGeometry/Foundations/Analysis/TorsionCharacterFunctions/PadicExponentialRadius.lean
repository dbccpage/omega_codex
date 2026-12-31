import Mathlib

namespace PadicSections
namespace G

open scoped Nat

theorem PadicExpConvergenceBall.norm_natCast (l : ℕ) [Fact l.Prime] (n : ℕ) : ‖(n : ℂ_[l])‖ = ‖(n : ℚ_[l])‖ := by
  have h := PadicComplex.norm_extends' l (n : ℚ_[l])
  rw [← h]
  congr 1
  simp

theorem PadicExpConvergenceBall.norm_natCast_le (l : ℕ) [Fact l.Prime] (n : ℕ) : ‖(n : ℂ_[l])‖ ≤ 1 := by
  rw [PadicExpConvergenceBall.norm_natCast]; exact_mod_cast Padic.norm_int_le_one (p := l) (n : ℤ)

theorem PadicExpConvergenceBall.norm_l (l : ℕ) [Fact l.Prime] : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  rw [PadicExpConvergenceBall.norm_natCast]; exact Padic.norm_p

theorem PadicExpConvergenceBall.norm_fact_inv (l : ℕ) [Fact l.Prime] (n : ℕ) (hn : n ≠ 0) :
    ‖((n ! : ℕ) : ℂ_[l])⁻¹‖ ≤ (l : ℝ) ^ (n - 1) := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have h0 : ((n ! : ℕ) : ℚ_[l]) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [norm_inv, PadicExpConvergenceBall.norm_natCast, Padic.norm_eq_zpow_neg_valuation h0, Padic.valuation_natCast,
    zpow_neg, inv_inv, zpow_natCast]
  have hv : padicValNat l (n !) ≤ n - 1 := by
    have := padicValNat_factorial_lt_of_ne_zero l hn; omega
  exact pow_le_pow_right₀ hl.le hv

theorem PadicExpConvergenceBall.norm_fact_inv' (l : ℕ) [Fact l.Prime] (n : ℕ) :
    ‖((n ! : ℕ) : ℂ_[l])⁻¹‖ ≤ (l : ℝ) ^ n := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (PadicExpConvergenceBall.norm_fact_inv l n hn.ne').trans (pow_le_pow_right₀ hl.le (Nat.sub_le n 1))

theorem PadicExpConvergenceBall.radius (l : ℕ) [Fact l.Prime] :
    (((l : NNReal)⁻¹ : NNReal) : ENNReal) ≤ (NormedSpace.expSeries ℂ_[l] ℂ_[l]).radius := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  refine FormalMultilinearSeries.le_radius_of_bound _ 1 (fun n => ?_)
  rw [NormedSpace.expSeries_eq_ofScalars, FormalMultilinearSeries.ofScalars_norm]
  push_cast
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := PadicExpConvergenceBall.norm_fact_inv l n hn.ne'
    have : (n ! : ℂ_[l])⁻¹ = ((n ! : ℕ) : ℂ_[l])⁻¹ := rfl
    rw [this]
    calc ‖((n ! : ℕ) : ℂ_[l])⁻¹‖ * ((l : ℝ)⁻¹) ^ n ≤ (l : ℝ) ^ (n - 1) * ((l : ℝ)⁻¹) ^ n :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = (l : ℝ)⁻¹ := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
          have hl0 : (l : ℝ) ≠ 0 := by positivity
          rw [show 0 + k + 1 - 1 = k by omega, show 0 + k + 1 = k + 1 by omega, pow_succ, ← mul_assoc,
            ← mul_pow, mul_inv_cancel₀ hl0, one_pow, one_mul]
      _ ≤ 1 := inv_le_one_of_one_le₀ hl.le

theorem PadicExpConvergenceBall.mem_ball (l : ℕ) [Fact l.Prime] (z : ℂ_[l]) (hz : ‖z‖ < (l : ℝ)⁻¹) :
    z ∈ Metric.eball (0 : ℂ_[l]) (NormedSpace.expSeries ℂ_[l] ℂ_[l]).radius := by
  refine lt_of_lt_of_le ?_ (PadicExpConvergenceBall.radius l)
  rw [edist_zero_right]
  exact_mod_cast (show ‖z‖₊ < (l : NNReal)⁻¹ by
    rw [← NNReal.coe_lt_coe]; push_cast; exact hz)

end G
end PadicSections
