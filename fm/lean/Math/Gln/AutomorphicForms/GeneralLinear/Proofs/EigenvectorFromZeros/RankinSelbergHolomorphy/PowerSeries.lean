import Mathlib

open Complex Filter
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HolomorphicSeriesIntegral

theorem summable_pow_sum_nat_tuple (n : ℕ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) : Summable fun ν : Fin n → ℕ => t ^ (∑ i, ν i) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).summable_iff]
    have e : ((fun ν : Fin (n + 1) → ℕ => t ^ (∑ i, ν i)) ∘ (Fin.consEquiv fun _ : Fin (n + 1) => ℕ)) = fun p : ℕ × (Fin n → ℕ) => t ^ p.1 * t ^ (∑ i, p.2 i) := by
      funext p
      simp [Fin.consEquiv, Fin.sum_univ_succ, pow_add]
    rw [e]
    exact Summable.mul_of_nonneg (f := fun a : ℕ => t ^ a) (g := fun ν : Fin n → ℕ => t ^ (∑ i, ν i)) (summable_geometric_of_lt_one h0 h1) ih
      (fun a => pow_nonneg h0 a) (fun ν => pow_nonneg h0 _)

theorem summable_zpow_sum_nonneg_int_tuple (n : ℕ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) : Summable fun lam : Fin n → ℤ => if 0 ≤ lam then t ^ (∑ i, lam i) else 0 := by
  have hi : Function.Injective (fun (ν : Fin n → ℕ) (j : Fin n) => (ν j : ℤ)) := by
    intro a b h; funext j; exact Nat.cast_injective (R := ℤ) (congrFun h j)
  rw [← hi.summable_iff]
  · convert summable_pow_sum_nat_tuple n t h0 h1 using 2 with ν
    have : (0 : Fin n → ℤ) ≤ fun j => (ν j : ℤ) := fun j => Int.natCast_nonneg _
    simp only [Function.comp, if_pos this]
    rw [← Nat.cast_sum, zpow_natCast]
  · intro lam hl
    rw [if_neg]
    intro h
    exact hl ⟨fun j => (lam j).toNat, by funext j; exact Int.toNat_of_nonneg (h j)⟩

theorem series (Q x ρ C : ℝ) (hQ : 1 < Q) (hρ0 : 0 < ρ) (hρ : ρ < Q ^ x) (n : ℕ) (b : (Fin n → ℤ) → ℂ)
    (hb : ∀ lam, 0 ≤ lam → ‖b lam‖ ≤ C * ρ ^ (∑ i, lam i)) (hz : ∀ lam, ¬ 0 ≤ lam → b lam = 0) :
    DifferentiableOn ℂ (fun s : ℂ => ∑' lam, b lam * ((Q : ℂ) ^ (-s)) ^ (∑ i, lam i)) {s | x < s.re} ∧
      ∀ s : ℂ, x < s.re → Summable fun lam => b lam * ((Q : ℂ) ^ (-s)) ^ (∑ i, lam i) := by
  have hQ0 : 0 < Q := by linarith
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ0.ne'
  set t := ρ * Q ^ (-x) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by
    rw [ht, Real.rpow_neg hQ0.le, ← div_eq_mul_inv, div_lt_one (by positivity)]; exact hρ
  have hu : Summable fun lam : Fin n → ℤ => |C| * if 0 ≤ lam then t ^ (∑ i, lam i) else 0 := (summable_zpow_sum_nonneg_int_tuple n t ht0 ht1).mul_left _
  have hle : ∀ (lam : Fin n → ℤ) (s : ℂ), s ∈ {s : ℂ | x < s.re} → ‖b lam * ((Q : ℂ) ^ (-s)) ^ (∑ i, lam i)‖ ≤ |C| * if 0 ≤ lam then t ^ (∑ i, lam i) else 0 := by
    intro lam s hs
    by_cases h : 0 ≤ lam
    · rw [if_pos h]
      obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg fun i _ => h i)
      have h1 := hb lam h
      rw [hd] at h1 ⊢
      simp only [zpow_natCast] at h1 ⊢
      rw [norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hQ0, ht, mul_pow, ← mul_assoc]
      have h2 : Q ^ (-s).re ≤ Q ^ (-x) := Real.rpow_le_rpow_of_exponent_le hQ.le (by simp only [neg_re]; linarith [show x < s.re from hs])
      have h3 : C * ρ ^ d ≤ |C| * ρ ^ d := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      exact mul_le_mul (h1.trans h3) (pow_le_pow_left₀ (by positivity) h2 d) (by positivity) (by positivity)
    · rw [hz lam h, if_neg h]; simp
  refine ⟨differentiableOn_tsum_of_summable_norm hu (fun lam => ?_) (isOpen_lt continuous_const Complex.continuous_re) hle, fun s hs => ?_⟩
  · by_cases h : 0 ≤ lam
    · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg fun i _ => h i)
      rw [hd]
      simp only [zpow_natCast]
      exact (((differentiable_id.neg.const_cpow (Or.inl hQc)).pow d).const_mul _).differentiableOn
    · simp only [hz lam h, zero_mul]; exact differentiableOn_const _
  · exact Summable.of_norm_bounded hu fun lam => hle lam s hs

end GeneralLinearForms.Proofs₂.HolomorphicSeriesIntegral
