import Gln.ForMathlib.Analysis.SumBounds
import Gln.ForMathlib.LinearAlgebra.PositiveForm.Adjoint
import Gln.ForMathlib.LinearAlgebra.PositiveForm.Determinant
later_mathlib

open Matrix Real

variable {ι : Type*} [Fintype ι]

theorem Real.exists_summable_gaussian_translate_le {s : ℝ} (hs : 0 < s) (c R : ℝ) :
    ∃ b : (ι → ℤ) → ℝ, Summable b ∧
      ∑' n, b n ≤ (exp ((c + s) ^ 2 / (4 * s) + s * R) * (1 + 2 / s)) ^ Fintype.card ι ∧
      ∀ (n : ι → ℤ) (x : ι → ℝ), ‖x‖ ≤ R →
        exp (c * ∑ i, |x i + n i| - π * s * ∑ i, (x i + n i) ^ 2) ≤ b n := by
  set A := (c + s) ^ 2 / (4 * s)
  have parabola (u : ℝ) : c * |u| - π * s * u ^ 2 ≤ A - s * |u| := by
    grw [le_sub_iff_add_le, le_div_iff₀ (by positivity), ← sq_abs u, ← two_le_pi]
    linarith [sq_nonneg (2 * s * |u| - (c + s)), sq_nonneg (s * |u|)]
  let f (k : ℤ) := exp (A + s * R) * exp (-s) ^ k.natAbs
  have sum_le (t) : ∑ k ∈ t, f k ≤ exp (A + s * R) * (1 + 2 / s) := by
    grw [← Finset.mul_sum, sum_exp_neg_pow_natAbs_le hs]
  have nonneg (k) : 0 ≤ f k := by positivity
  have product := RCLike.hasSum_pi_prod fun _ : ι => (summable_of_sum_le nonneg sum_le).hasSum
  refine ⟨_, product.summable, ?_, fun n x hx => ?_⟩
  · grw [product.tsum_eq, Finset.prod_const, Real.tsum_le_of_sum_le nonneg sum_le, Finset.card_univ]
  simp only [f, Finset.mul_sum, ← Finset.sum_sub_distrib, exp_sum, ← exp_nat_mul, ← exp_add]
  gcongr with i
  have triangle : ((n i).natAbs : ℝ) ≤ |x i + n i| + R := by
    grw [← hx, ← norm_le_pi_norm x i]
    simpa using abs_sub (x i + n i) (x i)
  linear_combination parabola (x i + n i) + s * triangle

open Complex MeasureTheory

variable [DecidableEq ι]

theorem Matrix.integral_comp_mulVec {𝕜 : Type*} [RCLike 𝕜] {P : Matrix ι ι ℝ} (det_ne : P.det ≠ 0)
    {f : (ι → ℝ) → 𝕜} (hf : Continuous f) : ∫ u, f (P *ᵥ u) = |P.det⁻¹| • ∫ v, f v :=
  calc _ = ∫ v, f v ∂volume.map (toLin' P) :=
        (integral_map (by fun_prop) hf.aestronglyMeasurable).symm
    _ = _ := by simp [Real.map_matrix_volume_pi_eq_smul_volume_pi det_ne]

open scoped MatrixOrder in
theorem Matrix.PosDef.integral_gaussian {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    ∫ u : ι → ℝ, rexp (-π * (u ⬝ᵥ Q *ᵥ u)) = (√Q.det)⁻¹ := by
  obtain ⟨P, rfl : Q = Pᵀ * P⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  have det_ne : P.det ≠ 0 := by simpa using hQ.det_pos
  calc _ = ∫ u, ∏ i, rexp (-π * (P *ᵥ u) i ^ 2) := by
        simp [← mulVec_mulVec, dotProduct_mulVec _ Pᵀ, vecMul_transpose, ← Real.exp_sum, sq,
          ← Finset.mul_sum, dotProduct.eq_1 (P *ᵥ _)]
    _ = |P.det⁻¹| • ∫ v : ι → ℝ, ∏ i, rexp (-π * v i ^ 2) :=
        integral_comp_mulVec det_ne (f := fun v ↦ ∏ i, rexp (-π * v i ^ 2)) (by fun_prop)
    _ = _ := by
        rw [integral_fintype_prod_volume_eq_pow fun t : ℝ ↦ rexp (-π * t ^ 2),
          _root_.integral_gaussian]
        simp [pi_ne_zero, Real.sqrt_mul_self_eq_abs]
