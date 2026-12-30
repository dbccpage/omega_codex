import Gln.GaussianModel.AllRanks.EntryTimes.Analysis.GaussianLaws

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Real MeasureTheory Grand Grand.Entry Grand.BallForms Filter Finset
open scoped RealInnerProductSpace

structure Stencil (k : ℕ) where
  ι : Type
  [fin : Fintype ι]
  c : ι → ℝ
  m : ι → ℤ
  ne_zero (i) : m i ≠ 0
  nonneg (θ : ℝ) : 0 ≤ 1 - ∑ i, c i * cos (m i * θ)
  small : ∃ C > 0, ∀ θ : ℝ, 1 - ∑ i, c i * cos (m i * θ) ≤ C * |θ| ^ (2 * k)

attribute [instance] Stencil.fin

instance (k : ℕ) : Nonempty (Stencil k) := by
  let a (i : ℕ) : ℝ := (-1) ^ (k - i) * k.choose i
  let A := ∑ i ∈ range (k + 1), a i * a i
  have pA : 0 < A := sum_pos' (fun _ _ => mul_self_nonneg _) ⟨k, by simp, by simp [a]⟩
  have key (θ : ℝ) : 1 - ∑ p : (range (k + 1)).offDiag, -(a p.1.1 * a p.1.2) / A *
      cos (((p.1.1 : ℤ) - p.1.2 : ℤ) * θ) = A⁻¹ * ‖Complex.exp (Complex.I * θ) - 1‖ ^ (2 * k) := by
    have e : (Complex.exp (Complex.I * θ) - 1) ^ k =
        ∑ i ∈ range (k + 1), (a i : ℂ) * Complex.exp ((i * θ : ℝ) * Complex.I) := by
      rw [sub_eq_add_neg, add_pow]
      refine sum_congr rfl fun i _ => ?_
      rw [← Complex.exp_nat_mul]; simp only [a]; push_cast; ring_nf
    have : ‖Complex.exp (Complex.I * θ) - 1‖ ^ (2 * k) =
        ∑ p ∈ range (k + 1) ×ˢ range (k + 1), a p.1 * a p.2 * cos ((p.1 - p.2) * θ) := by
      rw [pow_mul', ← norm_pow, e, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sum_mul_sum, ← sum_add_distrib,
        sum_product, sub_mul, cos_sub]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [this, ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag,
      sum_coe_sort _ fun p : ℕ × ℕ => -(a p.1 * a p.2) / A * cos (((p.1 : ℤ) - p.2 : ℤ) * θ)]
    simp only [sub_self, zero_mul, cos_zero, mul_one]
    rw [mul_add, inv_mul_cancel₀ pA.ne', sub_eq_add_neg, ← sum_neg_distrib, mul_sum]
    congr! 2; push_cast; ring
  refine ⟨⟨(range (k + 1)).offDiag, fun p => -(a p.1.1 * a p.1.2) / A, fun p => (p.1.1 : ℤ) - p.1.2,
    fun p => ?_, fun θ => by rw [key]; positivity, A⁻¹, by positivity, fun θ => ?_⟩⟩
  · have := (mem_offDiag.1 p.2).2.2; omega
  · rw [key]; gcongr; exact Real.norm_exp_I_mul_ofReal_sub_one_le

variable {k j : ℕ} (S : Stencil k)

theorem Stencil.sum_eq (h : k ≠ 0) : ∑ i, S.c i = 1 := by
  obtain ⟨C, -, H⟩ := S.small
  have a := S.nonneg 0
  have b := H 0
  simp [h] at a b
  linarith

def bell (x : Euc (Fin j)) : ℝ := exp (-π * ‖x‖ ^ 2)

theorem bell_pos (x : Euc (Fin j)) : 0 < bell x := exp_pos _

theorem bell_eq (x : Euc (Fin j)) : bell x = ∫ ξ, cos (2 * π * ⟪ξ, x⟫) ∂gauss 1 := by
  have := congrArg Complex.re (charFun_gauss Matrix.PosSemidef.one x)
  rw [Complex.ofReal_re, Matrix.one_mulVec, ← norm_sq_eq_dot, charFun_apply, ← RCLike.re_to_complex,
    ← integral_re] at this
  · rw [bell, ← this]
    simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re, real_inner_smul_right]
  · exact .of_bound (by fun_prop) 1 (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

def Stencil.kernel (y x : Euc (Fin j)) : ℝ :=
  bell x - ∑ i, S.c i * ((bell (x + (S.m i : ℝ) • y) + bell (x + (-S.m i : ℤ) • y)) / 2)

theorem Stencil.kernel_eq (y x : Euc (Fin j)) : S.kernel y x =
    ∫ ξ, cos (2 * π * ⟪ξ, x⟫) * (1 - ∑ i, S.c i * cos (S.m i * (2 * π * ⟪ξ, y⟫))) ∂gauss 1 := by
  have I (x : Euc (Fin j)) : Integrable (fun ξ => cos (2 * π * ⟪ξ, x⟫)) (gauss 1) :=
    integrable_of_abs_le (by fun_prop) fun _ => abs_cos_le_one _
  have J (a : ℝ) (u v : Euc (Fin j)) : Integrable
      (fun ξ => a * ((cos (2 * π * ⟪ξ, u⟫) + cos (2 * π * ⟪ξ, v⟫)) / 2)) (gauss 1) :=
    (((I u).add (I v)).div_const 2).const_mul a
  simp only [Stencil.kernel, bell_eq, ← integral_add (I _) (I _), ← integral_div, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => J .., ← integral_sub (I _) (integrable_finsetSum _ fun i _ => J ..)]
  congr with ξ
  rw [mul_sub, mul_one, mul_sum]
  congr! 2 with i
  simp only [← Int.cast_smul_eq_zsmul ℝ, inner_add_right, real_inner_smul_right, mul_add, cos_add,
    Int.cast_neg, neg_mul, mul_neg, cos_neg, sin_neg]
  ring_nf

theorem Stencil.kernel_le (j : ℕ) (L : ℝ) : ∀ᶠ C in atTop, ∀ y x : Euc (Fin j), ‖y‖ ≤ L →
    S.kernel y x ≤ C * ‖y‖ ^ k * bell ((2⁻¹ : ℝ) • x) := by
  obtain ⟨A, pA, hA⟩ := S.small
  obtain ⟨B, pB, hB⟩ := exists_abs_integral_le j (2 * k)
  let P := A * (2 * π) ^ (2 * k) * (B * √(1 : Matrix (Fin j) (Fin j) ℝ).trace ^ (2 * k))
  let Q := 1 + ∑ i, |S.c i| * exp (π * (|(S.m i : ℝ)| * L) ^ 2)
  filter_upwards [eventually_ge_atTop √(P * Q)] with C hC y x hy
  have := bell_pos ((2⁻¹ : ℝ) • x)
  have h₁ : |S.kernel y x| ≤ P * ‖y‖ ^ (2 * k) := by
    rw [S.kernel_eq]
    refine (hB (K := A * (2 * π * ‖y‖) ^ (2 * k)) .one (by positivity) fun ξ => ?_).trans_eq
      (by simp only [P, mul_pow]; ring)
    grw [abs_mul, abs_cos_le_one, abs_of_nonneg (S.nonneg _), hA, abs_mul, abs_real_inner_le_norm,
      abs_of_pos two_pi_pos]
    simp only [mul_pow]; exact le_of_eq (by ring)
  have far (v : Euc (Fin j)) {l : ℝ} (h : ‖v‖ ≤ l) :
      bell (x + v) ≤ exp (π * l ^ 2) * bell ((2⁻¹ : ℝ) • x) ^ 2 := by
    simp only [bell, ← exp_nat_mul, ← exp_add, exp_le_exp, norm_smul]
    have h' : ‖x‖ ^ 2 ≤ (‖x + v‖ + l) ^ 2 := by
      gcongr; linarith [norm_le_add_norm_add x v]
    norm_num
    nlinarith [mul_nonneg pi_pos.le (sq_nonneg (‖x + v‖ - l)), mul_le_mul_of_nonneg_left h' pi_pos.le]
  have h₂ : |S.kernel y x| ≤ Q * bell ((2⁻¹ : ℝ) • x) ^ 2 := by
    simp only [Stencil.kernel, Q, add_mul, sum_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)))
    · simpa [abs_of_pos (bell_pos _)] using far 0 norm_zero.le
    rw [abs_mul, abs_of_pos (half_pos (add_pos (bell_pos _) (bell_pos _))), mul_assoc]
    have l : ‖(S.m i : ℝ) • y‖ ≤ |(S.m i : ℝ)| * L := by rw [norm_smul, norm_eq_abs]; gcongr
    gcongr
    linarith [far _ l, far ((-S.m i : ℤ) • y) (l := |(S.m i : ℝ)| * L) (by rwa [neg_smul, norm_neg, ← Int.cast_smul_eq_zsmul ℝ])]
  grw [← hC]
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [← sq_abs, sq, mul_pow, mul_pow, sq_sqrt (by positivity)]
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)).trans_eq (by ring)

end FormsAsCovers.Infinity.Patch
