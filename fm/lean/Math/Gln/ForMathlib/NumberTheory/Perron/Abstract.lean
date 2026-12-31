import Gln.ForMathlib.NumberTheory.Perron.Removable
import Gln.ForMathlib.NumberTheory.ZeroFreeRegion.Bounds

open Finset

namespace Science.Perron

open Science.ZeroFreeRegion

lemma norm_le_of_isLFunction {θ A D Q : ℝ} {δ : ℕ} {E : ℂ → ℂ} {b : ℕ → ℂ} (h : IsLFunction θ A D Q δ E b)
    (n : ℕ) : ‖b n‖ ≤ D * (1 + Real.log n) := by
  refine (h.coeff n).trans (mul_le_mul_of_nonneg_left ?_ h.coeff_nonneg)
  linarith [ArithmeticFunction.vonMangoldt_le_log (n := n)]

theorem norm_sum_sub_le_of_zeroFree {θ c₀ : ℝ} (A D K : ℝ) (hθ : θ < 1) (hc₀ : 0 < c₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (Q : ℝ) (δ : ℕ) (E : ℂ → ℂ) (b : ℕ → ℂ), IsLFunction θ A D Q δ E b →
      ZeroFree c₀ Q E → ∀ x y : ℝ, 2 ≤ x → Real.log Q ≤ K * √(Real.log x) → 1 ≤ y → y ≤ x →
        ‖∑ n ∈ Icc 1 ⌊y⌋₊, b n - δ * y‖ ≤ C * x * Real.exp (-c * √(Real.log x)) := by
  obtain ⟨c, B, hc, hcc, hcθ, -, h⟩ := exists_logDeriv_bound A D hθ hc₀
  obtain ⟨c', C, hc', hC, k⟩ := norm_sum_sub_le_of_logDeriv c K D B hc
  refine ⟨c', C, hc', hC, fun Q δ E b hE hZ x y hx hQ hy hyx => ?_⟩
  simpa using k b E δ 0 1 Q hE.one_le (by simpa using hE.delta_le) (by simp) (by norm_num) le_rfl
    (fun n _ => norm_le_of_isLFunction hE n) (fun s hs _ => by
      have hs' : s ∈ region c Q := hs.le
      exact ⟨hE.analytic s (lt_re_of_mem_region hc.le hcθ hE.one_le hs'),
        hZ s (region_mono hc.le hcc hE.one_le le_rfl hs'), by simpa [ell] using (h Q δ E b hE).1 hZ s hs'⟩)
    (fun s hs => hE.logDeriv_eq hs) x y hx hQ hy hyx

theorem norm_sum_sub_le_of_exceptionalZero {θ c₀ : ℝ} (A D K : ℝ) (hθ : θ < 1) (hc₀ : 0 < c₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (Q : ℝ) (δ : ℕ) (E : ℂ → ℂ) (b : ℕ → ℂ) (β : ℝ), IsLFunction θ A D Q δ E b →
      θ < β → 1 / 2 ≤ β → ExceptionalZero c₀ Q E β →
      ∀ x y : ℝ, 2 ≤ x → Real.log Q ≤ K * √(Real.log x) → 1 ≤ y → y ≤ x →
        ‖∑ n ∈ Icc 1 ⌊y⌋₊, b n - δ * y + (y ^ β / β : ℝ)‖ ≤ C * x * Real.exp (-c * √(Real.log x)) := by
  obtain ⟨c, B, hc, hcc, hcθ, -, h⟩ := exists_logDeriv_bound A D hθ hc₀
  obtain ⟨c', C, hc', hC, k⟩ := norm_sum_sub_le_of_logDeriv c K D B hc
  refine ⟨c', C, hc', hC, fun Q δ E b β hE hθβ hβ hZ x y hx hQ hy hyx => ?_⟩
  have hβ1 : β ≤ 1 := by
    by_contra h1
    exact hE.ne_zero (s := β) (by simpa using h1) hZ.zero
  simpa only [one_mul] using k b E δ 1 β Q hE.one_le (by simpa using hE.delta_le) (by simp) hβ hβ1
    (fun n _ => norm_le_of_isLFunction hE n) (fun s hs hsβ => by
      have hs' : s ∈ region c Q := hs.le
      exact ⟨hE.analytic s (lt_re_of_mem_region hc.le hcθ hE.one_le hs'),
        fun h0 => hsβ (hZ.unique s (region_mono hc.le hcc hE.one_le le_rfl hs') h0),
        (h Q δ E b hE).2 β hθβ hZ s hs' hsβ⟩)
    (fun s hs => hE.logDeriv_eq hs) x y hx hQ hy hyx

end Science.Perron
