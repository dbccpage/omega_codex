import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.CurveLevel

namespace PadicSections
namespace Y

private theorem norm_natCast_eq_zpow_padicValNat (q : ℕ) [Fact q.Prime] (M : ℕ) (hM : 0 < M) :
    ‖(M : ℂ_[q])‖ = (q : ℝ) ^ (-((padicValNat q M : ℕ) : ℤ)) := by
  have h1 : ((M : ℚ_[q]) : ℂ_[q]) = (M : ℂ_[q]) := by
    rw [show ((M : ℚ_[q]) : ℂ_[q]) = algebraMap ℚ_[q] ℂ_[q] (M : ℚ_[q]) from rfl, map_natCast]
  have hM' : (M : ℚ_[q]) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← h1, PadicComplex.norm_extends', Padic.norm_eq_zpow_neg_valuation hM',
    Padic.valuation_natCast]

private theorem norm_inv_natCast_succ_le₂ (q : ℕ) [Fact q.Prime] (n : ℕ) :
    ‖(((n + 1 : ℕ) : ℂ_[q]))⁻¹‖ ≤ ((n + 1 : ℕ) : ℝ) := by
  rw [norm_inv, norm_natCast_eq_zpow_padicValNat q (n + 1) (Nat.succ_pos n), ← zpow_neg, neg_neg, zpow_natCast]
  have hd : q ^ padicValNat q (n + 1) ≤ n + 1 :=
    Nat.le_of_dvd (Nat.succ_pos n) pow_padicValNat_dvd
  exact_mod_cast hd

theorem padicLogBoundedOnDiscreteSubfield_holds : PadicLogBoundedOnDiscretelyValuedField := by
  intro q _ Lg K2 hLg hK
  obtain ⟨π, hπK, hπ0, hπ1, hval⟩ := hK
  have hγ : ∀ γ ∈ K2, ‖γ - 1‖ < 1 → ‖γ - 1‖ ≤ ‖π‖ := by
    intro γ hγK h
    by_cases h0 : γ - 1 = 0
    · rw [h0, norm_zero]; exact hπ0.le
    · obtain ⟨k, hk⟩ := hval (γ - 1) (sub_mem hγK (one_mem _)) h0
      rw [hk] at h ⊢
      have hk1 : 1 ≤ k := by
        by_contra hlt
        have : 1 ≤ ‖π‖ ^ k := one_le_zpow_of_nonpos₀ hπ0 hπ1.le (by omega)
        linarith
      calc ‖π‖ ^ k ≤ ‖π‖ ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ hπ0 hπ1.le hk1
        _ = ‖π‖ := zpow_one _
  have hs0 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := ‖π‖)
    (by rw [Real.norm_eq_abs, abs_of_pos hπ0]; exact hπ1)
  have hs : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖π‖ ^ (n + 1)) :=
    ((summable_nat_add_iff 1).mpr hs0).congr (fun n => by simp)
  obtain ⟨N, hN⟩ := exists_nat_gt (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖π‖ ^ (n + 1))
  refine ⟨N, fun γ hγK hγ1 => ?_⟩
  have hb : ‖Lg γ‖ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖π‖ ^ (n + 1) := by
    refine (hLg γ hγ1).norm_le_of_bounded hs.hasSum (fun n => ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact mul_le_mul (norm_inv_natCast_succ_le₂ q n) (pow_le_pow_left₀ (norm_nonneg _) (hγ γ hγK hγ1) _)
      (by positivity) (by positivity)
  have hq : N < q ^ N := Nat.lt_pow_self (Fact.out : q.Prime).one_lt
  have hq' : (N : ℝ) ≤ (q : ℝ) ^ (N : ℤ) := by
    rw [zpow_natCast]; exact_mod_cast hq.le
  linarith

end Y
end PadicSections
