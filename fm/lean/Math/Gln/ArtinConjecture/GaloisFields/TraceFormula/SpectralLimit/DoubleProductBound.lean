import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.SpectralSideMean

theorem poly_gauss (D : ℕ) (c B : ℝ) (hc : 0 ≤ c) (hB : 0 ≤ B) : ∃ C > (0 : ℝ), ∀ t : ℝ,
    (1 + B + |t|) ^ D * Real.exp (c * |t| - t ^ 2) ≤ C * Real.exp (-t ^ 2 / 2) := by
  refine ⟨(D.factorial : ℝ) * Real.exp (1 + B + (1 + c) ^ 2 / 2), by positivity, fun t => ?_⟩
  have hy : 0 ≤ 1 + B + |t| := by positivity
  have h1 : (1 + B + |t|) ^ D ≤ D.factorial * Real.exp (1 + B + |t|) := by
    have := Real.pow_div_factorial_le_exp (1 + B + |t|) hy D
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have h2 : Real.exp (1 + B + |t|) * Real.exp (c * |t| - t ^ 2) ≤
      Real.exp (1 + B + (1 + c) ^ 2 / 2) * Real.exp (-t ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    nlinarith [sq_nonneg (|t| - (1 + c))]
  calc (1 + B + |t|) ^ D * Real.exp (c * |t| - t ^ 2)
      ≤ D.factorial * Real.exp (1 + B + |t|) * Real.exp (c * |t| - t ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = D.factorial * (Real.exp (1 + B + |t|) * Real.exp (c * |t| - t ^ 2)) := by ring
    _ ≤ D.factorial * (Real.exp (1 + B + (1 + c) ^ 2 / 2) * Real.exp (-t ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

theorem norm_le_re_im (z : ℂ) (B : ℝ) (h : |z.re| ≤ B) : 1 + ‖z‖ ≤ 1 + B + |z.im| := by
  have := Complex.norm_le_abs_re_add_abs_im z; linarith

theorem norm_prod_prod_le_prod_one_add_norm_pow {m : ℕ} (f : Fin m → Fin m → ℂ) (u : Fin m → ℂ)
    (hf : ∀ a b, ‖f a b‖ ≤ (1 + ‖u a‖) * (1 + ‖u b‖)) :
    ‖∏ a, ∏ b, f a b‖ ≤ ∏ a, (1 + ‖u a‖) ^ (2 * m) := by
  rw [norm_prod]
  calc ∏ a, ‖∏ b, f a b‖ = ∏ a, ∏ b, ‖f a b‖ := by simp [norm_prod]
    _ ≤ ∏ a, ∏ b, (1 + ‖u a‖) * (1 + ‖u b‖) :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
          fun a _ => Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b _ => hf a b
    _ = ∏ a, (1 + ‖u a‖) ^ (2 * m) := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ => ?_
        ring

theorem fac_add (z w : ℂ) : ‖z + w‖ ≤ (1 + ‖z‖) * (1 + ‖w‖) := by
  have := norm_add_le z w; nlinarith [norm_nonneg z, norm_nonneg w]

theorem fac_sub (z w : ℂ) : ‖z - w‖ ≤ (1 + ‖z‖) * (1 + ‖w‖) := by
  have := norm_sub_le z w; nlinarith [norm_nonneg z, norm_nonneg w]

theorem fac_one (z w : ℂ) : ‖(1 : ℂ)‖ ≤ (1 + ‖z‖) * (1 + ‖w‖) := by
  rw [norm_one]; nlinarith [norm_nonneg z, norm_nonneg w]

end ArtinGaloisProofs.SpectralSideMean
