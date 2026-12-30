import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.PadicLimits

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace PadicLimitIntegrality

variable {l : ℕ} [hl : Fact l.Prime]

theorem padicInt_exists_limit_of_compatible (c : ℕ → ℤ_[l]) (hc : ∀ j, c (j + 1) - c j ∈ Ideal.span {(l : ℤ_[l]) ^ j}) :
    ∃ x : ℤ_[l], ∀ j, x - c j ∈ Ideal.span {(l : ℤ_[l]) ^ j} := by
  have hpre : IsPrecomplete (IsLocalRing.maximalIdeal ℤ_[l]) ℤ_[l] := inferInstance
  have tele : ∀ m d, c (m + d) - c m ∈ Ideal.span {(l : ℤ_[l]) ^ m} := by
    intro m d
    induction d with
    | zero => simp
    | succ d ih =>
      have h2 : c (m + d + 1) - c (m + d) ∈ Ideal.span {(l : ℤ_[l]) ^ m} :=
        Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_add_right m d)) (hc (m + d))
      have : c (m + (d + 1)) - c m = (c (m + d + 1) - c (m + d)) + (c (m + d) - c m) := by
        rw [← add_assoc]; ring
      rw [this]
      exact Ideal.add_mem _ h2 ih
  obtain ⟨L, hL⟩ := hpre.prec (f := c) (by
    intro m n hmn
    rw [SModEq.sub_mem, PadicSections.G.PadicSpanTelescoping.span_eq]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [← neg_sub]
    exact (Ideal.neg_mem_iff _).2 (tele m d))
  refine ⟨L, fun j => ?_⟩
  have := hL j
  rw [SModEq.sub_mem, PadicSections.G.PadicSpanTelescoping.span_eq] at this
  rw [← neg_sub]
  exact (Ideal.neg_mem_iff _).2 this

theorem padic_norm_prime_pow_mul (J : ℕ) (x : ℚ_[l]) : ‖(l : ℚ_[l]) ^ J * x‖ = ((l : ℝ) ^ J)⁻¹ * ‖x‖ := by
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]

theorem padic_norm_inv_prime_pow_mul (J : ℕ) (x : ℚ_[l]) : ‖((l : ℚ_[l]) ^ J)⁻¹ * x‖ = (l : ℝ) ^ J * ‖x‖ := by
  rw [norm_mul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]

theorem good_ex {n : Type} [Fintype n] (v : n → ℚ_[l]) : ∃ J, ∀ i, ‖(l : ℚ_[l]) ^ J * v i‖ ≤ 1 := by
  have h1 : (1 : ℝ) < l := by exact_mod_cast hl.out.one_lt
  have hpos : ∀ J : ℕ, (0 : ℝ) < (l : ℝ) ^ J := fun J => pow_pos (by linarith) J
  choose J hJ using fun i => pow_unbounded_of_one_lt ‖v i‖ h1
  refine ⟨∑ i, J i, fun i => ?_⟩
  rw [padic_norm_prime_pow_mul, inv_mul_le_iff₀ (hpos _), mul_one]
  exact (hJ i).le.trans (pow_le_pow_right₀ h1.le
    (Finset.single_le_sum (fun j _ => Nat.zero_le (J j)) (Finset.mem_univ i)))

theorem div_int (J : ℕ) (z : ℤ_[l]) (hz : z ∈ Ideal.span {(l : ℤ_[l]) ^ J}) :
    ‖((l : ℚ_[l]) ^ J)⁻¹ * (z : ℚ_[l])‖ ≤ 1 := by
  rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at hz
  have hz' : ‖(z : ℚ_[l])‖ ≤ ((l : ℝ) ^ J)⁻¹ := by
    have := hz
    rw [_root_.zpow_neg, zpow_natCast] at this
    exact this
  rw [padic_norm_inv_prime_pow_mul]
  have hpos : (0 : ℝ) < (l : ℝ) ^ J := pow_pos (by exact_mod_cast hl.out.pos) J
  calc (l : ℝ) ^ J * ‖(z : ℚ_[l])‖ ≤ (l : ℝ) ^ J * ((l : ℝ) ^ J)⁻¹ :=
        mul_le_mul_of_nonneg_left hz' hpos.le
    _ = 1 := mul_inv_cancel₀ hpos.ne'

end PadicLimitIntegrality
end G
end PadicSections
