import Gln.ForMathlib.Entropy.Basic
later_mathlib

open Function Real Finset
open Fintype (card)
open scoped BigOperators

namespace Discrete

variable {Γ Δ α β σ : Type} [Fintype Γ] [Fintype Δ] [Fintype σ] {T : SampleSpace → Γ}

theorem Uniform.entropy_prodMap {T : SampleSpace → Γ × Δ} (hT : Uniform T) (f : Γ → α) (g : Δ → β) :
    entropy (Prod.map f g ∘ T) = entropy ((f ·.1) ∘ T) + entropy ((g ·.2) ∘ T) := by
  simp only [hT.entropy_comp, ← expect_add_distrib]
  refine expect_congr rfl fun x mem => ?_
  rw [surprisal, surprisal, surprisal, ← neg_add,
    ← log_mul (prob_pos mem (by rfl)).ne' (prob_pos mem (by rfl)).ne',
    ← univ_product_univ, ← prob_product_and (f · = f x.1) (g · = g x.2)]
  simp [Prod.ext_iff]

theorem Uniform.entropy_le_of_expect_sq_le (hT : Uniform T) {κ : Γ → σ → ℤ} {s : ℝ} (hs : 1 ≤ s)
    (le : ∀ i, 𝔼 x, (κ x i : ℝ) ^ 2 ≤ s ^ 2) : entropy (κ ∘ T) ≤ card σ * (log s + 4) := by
  have := hT.nonempty
  have abs_le (z : ℝ) : |z| ≤ s + z ^ 2 / s := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|z| - s), sq_abs z]
  have mean (i) : 𝔼 x, |(κ x i : ℝ)| ≤ s + s ^ 2 / s := by
    grw [abs_le, expect_add_distrib, ← expect_div, le, Fintype.expect_const]
  have log_le : log (1 + 2 / s⁻¹) ≤ log (s * exp 2) := by
    grw [← add_one_le_exp, div_inv_eq_mul]
    gcongr
    linarith
  grw [hT.entropy_le_of_expect_abs_le (inv_pos.2 (one_pos.trans_le hs)) mean, log_le,
    log_mul (by positivity) (by positivity), log_exp]
  exact le_of_eq (by field)

end Discrete
