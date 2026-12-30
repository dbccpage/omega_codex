import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace FiniteCoverTheory.Isolation.Fejer
open Finset Real
open scoped ComplexConjugate

def e (x : ℝ) : ℂ := Complex.exp (Complex.I * (2 * π * x : ℝ))

@[simp] theorem e_zero : e 0 = 1 := by simp [e]

theorem e_add (x y) : e (x + y) = e x * e y := by simp [e, mul_add, Complex.exp_add]

theorem e_sum {ι} (s : Finset ι) (x : ι → ℝ) : e (∑ l ∈ s, x l) = ∏ l ∈ s, e (x l) := by simp [e, mul_sum, Complex.exp_sum]

theorem e_nat_mul (a : ℕ) (x) : e (a * x) = e x ^ a := by simpa using e_sum (range a) fun _ => x

theorem e_int (m : ℤ) : e m = 1 := by rw [← Complex.exp_int_mul_two_pi_mul_I m, e]; congr 1; push_cast; ring

theorem conj_e (x) : conj (e x) = e (-x) := by rw [e, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]; simp [e]

@[simp] theorem norm_e (x) : ‖e x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem norm_e_sub_le (x) : ‖e x - 1‖ ≤ 8 * |x| := by
  refine norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [norm_mul, norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) (abs_nonneg x)

theorem le_norm_e_sub {x : ℝ} (h : |x| ≤ 1 / 2) : 4 * |x| ≤ ‖e x - 1‖ := by
  have a : |π * x| = π * |x| := by rw [abs_mul, abs_of_pos pi_pos]
  have := mul_abs_le_abs_sin (x := π * x) (by rw [a]; nlinarith [pi_pos])
  rw [a, ← mul_assoc, div_mul_cancel₀ _ pi_ne_zero] at this
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * π * x / 2 = π * x by ring, norm_mul, Real.norm_two, norm_eq_abs]
  linarith

def dir (R : ℕ) (x : ℝ) : ℂ := ∑ a ∈ range R, e (a * x)

theorem dir_sub_int (R x) (m : ℤ) : dir R (x - m) = dir R x := by
  simp only [dir, e_nat_mul]; rw [sub_eq_add_neg, e_add, ← Int.cast_neg, e_int, mul_one]

theorem norm_dir_mul (R x) : ‖dir R x‖ * ‖e x - 1‖ = ‖e (R * x) - 1‖ := by simp only [dir, e_nat_mul, ← norm_mul, geom_sum_mul]

theorem norm_dir_le (R) {x γ : ℝ} (hγ : 0 < γ) (h : |x| ∈ Set.Icc γ (1 / 2)) : ‖dir R x‖ ≤ 1 / (2 * γ) := by
  have := (norm_dir_mul R x).trans_le (norm_sub_le ..)
  rw [norm_e, norm_one] at this
  rw [le_div_iff₀ (by positivity)]
  nlinarith [le_norm_e_sub h.2, h.1, norm_nonneg (dir R x)]

theorem le_norm_dir {R : ℕ} {x : ℝ} (h : R * |x| ≤ 1 / 2) : R / 2 ≤ ‖dir R x‖ := by
  obtain rfl | n := eq_or_ne x 0
  · simp [dir]
  have := le_norm_e_sub (x := R * x) (by rwa [abs_mul, Nat.abs_cast])
  rw [← norm_dir_mul, abs_mul, Nat.abs_cast] at this
  refine le_of_mul_le_mul_right ?_ (abs_pos.2 n)
  nlinarith [norm_e_sub_le x, norm_nonneg (dir R x)]

variable {ι : Type} [Fintype ι]

theorem prod_dir [DecidableEq ι] (R : ι → ℕ) (x : ι → ℝ) : (∏ l, ‖dir (R l) (x l)‖ ^ 2 : ℝ) =
    ∑ a ∈ Fintype.piFinset fun l => range (R l), ∑ b ∈ Fintype.piFinset fun l => range (R l), e (∑ l, (a l - b l) * x l) := by
  have : ∏ l, dir (R l) (x l) = ∑ a ∈ Fintype.piFinset fun l => range (R l), e (∑ l, a l * x l) := by simp only [dir, prod_univ_sum, e_sum]
  rw [prod_pow, ← norm_prod, Complex.ofReal_pow, ← Complex.mul_conj', this, map_sum, sum_mul_sum]
  simp only [conj_e, ← e_add, sub_mul, sum_sub_distrib, ← sub_eq_add_neg]

theorem mean {R : ι → ℕ} {α : ι → ℝ} {M : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ c : ι → ℤ, c ≠ 0 → (∀ l, |c l| ≤ R l) → |∑ l, c l * α l| ∈ Set.Icc γ (1 / 2)) (hM : ∏ l, (R l : ℝ) ≤ M * γ) (x : ι → ℝ) :
    |∑ j ∈ range M, ∏ l, ‖dir (R l) (j * α l + x l)‖ ^ 2 - M * ∏ l, (R l : ℝ)| ≤ M * (∏ l, (R l : ℝ)) / 2 := by
  classical
  rw [← norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_sum]
  simp only [prod_dir]
  set P := Fintype.piFinset fun l => range (R l)
  have c : ∏ l, (R l : ℝ) = #P := by simp [P]
  rw [c] at hM ⊢
  have key : ∀ a ∈ P, ∀ b ∈ P, ‖∑ j ∈ range M, e (∑ l, (a l - b l) * (j * α l + x l)) - if a = b then (M : ℂ) else 0‖ ≤ 1 / (2 * γ) := by
    intro a ha b hb
    obtain rfl | n := eq_or_ne a b
    · simp [hγ.le]
    simp only [P, Fintype.mem_piFinset, mem_range] at ha hb
    have := norm_dir_le M hγ (h (fun l => a l - b l) (fun z => n (funext fun l => by have := congrFun z l; simp at this; omega))
      fun l => by have := ha l; have := hb l; rw [abs_le]; omega)
    refine le_trans (le_of_eq ?_) this
    simp only [mul_add, sum_add_distrib, e_add, ← sum_mul, n, ↓reduceIte, sub_zero, norm_mul, norm_e, mul_one, dir, mul_sum]
    simp [mul_left_comm]
  have d : ((M * #P : ℝ) : ℂ) = ∑ a ∈ P, ∑ b ∈ P, if a = b then (M : ℂ) else 0 := by simp [mul_comm]
  rw [d, sum_comm]
  simp only [sum_comm (s := range M), ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun a ha => norm_sum_le_of_le _ (key a ha)).trans ?_
  simp only [sum_const, nsmul_eq_mul]
  calc _ ≤ #P * (M * γ * (1 / (2 * γ))) := by gcongr
    _ = _ := by field_simp

end FiniteCoverTheory.Isolation.Fejer
