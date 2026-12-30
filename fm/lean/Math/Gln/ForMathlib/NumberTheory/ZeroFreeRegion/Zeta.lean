import Gln.ForMathlib.Complements
import Gln.ForMathlib.Calculus.Zeta

open Complex Set Filter Topology MeasureTheory
open scoped ArithmeticFunction.vonMangoldt

namespace Science.ZeroFreeRegion

theorem zeta_re_eq_tsum {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta σ).re = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
  rw [← (Calculus.hasSum_zeta_re hσ).tsum_eq]
  exact tsum_congr fun n => by rw [Real.rpow_neg (by positivity), one_div, Nat.cast_succ]

theorem zeta_re_bounds {σ : ℝ} (hσ : 1 < σ) :
    1 / (σ - 1) ≤ (riemannZeta σ).re ∧ 1 ≤ (riemannZeta σ).re ∧
      (riemannZeta σ).re ≤ σ / (σ - 1) := by
  have anti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Ici ((1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    simp only [Nat.cast_one, mem_Ici] at hx
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by linarith)
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := Real.summable_nat_rpow.2 (by linarith)
  have hnn : ∀ t ∈ Ioi ((1 : ℕ) : ℝ), 0 ≤ t ^ (-σ) := by
    intro t ht
    simp only [Nat.cast_one, mem_Ioi] at ht
    positivity
  have hint : ∫ x in Ioi ((1 : ℕ) : ℝ), x ^ (-σ) = 1 / (σ - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) (by simp)]
    have : σ - 1 ≠ 0 := by linarith
    have : -σ + 1 ≠ 0 := by linarith
    simp; field_simp; ring
  have h1 := anti.integral_le_tsum_comp_add 1 hs hnn
  have h2 := anti.tsum_comp_add_le_integral 1
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by simp)) hnn
  have hs1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := (summable_nat_add_iff 1).2 hs
  have h3 := hs1.tsum_eq_zero_add
  have h4 : 0 ≤ ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (-σ) := tsum_nonneg fun _ => by positivity
  rw [hint] at h1 h2
  rw [zeta_re_eq_tsum hσ]
  simp only [zero_add, Nat.cast_one, Real.one_rpow] at h3
  refine ⟨h1, by linarith, ?_⟩
  have : σ / (σ - 1) = 1 + 1 / (σ - 1) := by
    have : σ - 1 ≠ 0 := by linarith
    field_simp; ring
  linarith

theorem summable_vonMangoldt_div_log {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => Λ n / ((n : ℝ) ^ σ * Real.log n)) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := Real.summable_nat_rpow.2 (by linarith)
  refine hs.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
  · have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    have := Real.log_natCast_nonneg n
    positivity
  · rcases eq_or_lt_of_le (Real.log_natCast_nonneg n) with h | h
    · rw [← h]; simp; positivity
    · have hn : (0 : ℝ) < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp at h
        · exact_mod_cast hn
      have := ArithmeticFunction.vonMangoldt_le_log (n := n)
      rw [Real.rpow_neg hn.le, div_le_iff₀ (by positivity)]
      field_simp
      exact this

theorem tsum_vonMangoldt_div_log_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, Λ n / ((n : ℝ) ^ σ * Real.log n) ≤ Real.log (σ / (σ - 1)) := by
  rw [← log_riemannZeta_eq hσ]
  obtain ⟨-, h1, h2⟩ := zeta_re_bounds hσ
  exact Real.log_le_log (by linarith) h2

private theorem vonMangoldt_term_le {σ ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Λ n / (n : ℝ) ^ σ ≤ (Λ n / ((n : ℝ) ^ (σ - ε) * Real.log n)
      - Λ n / ((n : ℝ) ^ σ * Real.log n)) / ε := by
  rcases le_or_gt n 1 with h | h
  · interval_cases n <;> simp
  have hn : (1 : ℝ) < n := by exact_mod_cast h
  have hl : 0 < Real.log n := Real.log_pos hn
  have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  have h1 : ε * Real.log n + 1 ≤ (n : ℝ) ^ ε := by
    rw [Real.rpow_def_of_pos (by linarith), mul_comm (Real.log n)]
    exact Real.add_one_le_exp _
  have hp : 0 < (n : ℝ) ^ σ := by positivity
  have hq : 0 < (n : ℝ) ^ ε := by positivity
  rw [Real.rpow_sub (by linarith), le_div_iff₀ hε]
  have : Λ n / ((n : ℝ) ^ σ / (n : ℝ) ^ ε * Real.log n) - Λ n / ((n : ℝ) ^ σ * Real.log n)
      = Λ n / (n : ℝ) ^ σ * (((n : ℝ) ^ ε - 1) / Real.log n) := by
    field_simp
  rw [this]
  gcongr
  rw [le_div_iff₀ hl]; linarith

theorem summable_vonMangoldt_div {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => Λ n / (n : ℝ) ^ σ) := by
  have h1 := summable_vonMangoldt_div_log (σ := σ - (σ - 1) / 2) (by linarith)
  have h2 := summable_vonMangoldt_div_log hσ
  refine ((h1.sub h2).div_const ((σ - 1) / 2)).of_nonneg_of_le (fun n => ?_)
    (vonMangoldt_term_le (by linarith))
  have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  positivity

theorem tsum_vonMangoldt_div_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, Λ n / (n : ℝ) ^ σ ≤ 4 + 4 / (σ - 1) := by
  obtain ⟨x, rfl⟩ : ∃ x, σ = 1 + x := ⟨σ - 1, by ring⟩
  have hx : 0 < x := by linarith
  have h0 : 1 < 1 + x - x / 2 := by linarith
  have h1 := summable_vonMangoldt_div_log h0
  have h2 := summable_vonMangoldt_div_log hσ
  have h3 := (summable_vonMangoldt_div hσ).tsum_le_tsum
    (vonMangoldt_term_le (σ := 1 + x) (ε := x / 2) (by linarith)) ((h1.sub h2).div_const _)
  rw [tsum_div_const, h1.tsum_sub h2, ← log_riemannZeta_eq h0, ← log_riemannZeta_eq hσ] at h3
  obtain ⟨-, a1, a2⟩ := zeta_re_bounds h0
  obtain ⟨b0, b1, -⟩ := zeta_re_bounds hσ
  generalize (riemannZeta (1 + x - x / 2 : ℝ)).re = u at *
  generalize (riemannZeta (1 + x : ℝ)).re = v at *
  rw [← Real.log_div (by linarith) (by linarith)] at h3
  have h4 := Real.log_le_sub_one_of_pos (x := u / v) (by positivity)
  refine h3.trans ?_
  rw [div_le_iff₀ (by linarith)]
  simp only [add_sub_cancel_left] at b0 ⊢
  have e1 : (1 + x - x / 2) / (1 + x - x / 2 - 1) = 1 + 2 / x := by
    rw [show 1 + x - x / 2 - 1 = x / 2 by ring]; field_simp; ring
  have e2 : (4 + 4 / x) * (x / 2) = 2 * x + 2 := by field_simp; ring
  rw [e1] at a2
  rw [e2]
  have : u / v ≤ x + 2 := by
    rw [div_le_iff₀ (by linarith)]
    calc u ≤ 1 + 2 / x := a2
      _ = (x + 2) * (1 / x) := by field_simp
      _ ≤ _ := by gcongr
  linarith

end Science.ZeroFreeRegion
