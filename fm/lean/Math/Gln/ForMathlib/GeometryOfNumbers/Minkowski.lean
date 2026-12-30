import Gln.ForMathlib.Group.AbelianIndex
import Gln.ForMathlib.LinearAlgebra.Determinant.MaximalDeterminantBasis
import Gln.ForMathlib.LinearAlgebra.PositiveForm.Basic
import Gln.ForMathlib.LinearAlgebra.SmallEntries.EntryBound

open Finset Module

theorem Int.exists_eq_smul_dotProduct_eq_one {ι : Type*} [Fintype ι] (j : ι) (a : ι → ℤ) :
    ∃ (d : ℤ) (m u : ι → ℤ), a = d • m ∧ m ⬝ᵥ u = 1 := by
  obtain ⟨m, eq, one⟩ := Finset.univ.extract_gcd a ⟨j, by simp⟩
  obtain ⟨u, hu⟩ := Finset.univ.gcd_eq_sum_mul m
  exact ⟨_, m, u, funext (eq · (by simp)), hu.symm.trans one⟩

open Matrix MeasureTheory Submodule in
theorem Matrix.exists_ne_zero_norm_mulVec_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ}
    (ne : A.det ≠ 0) {R : ℝ} (hR : 0 < R) (lt : |A.det| < R ^ Fintype.card ι) :
    ∃ x : ι → ℤ, x ≠ 0 ∧ ‖A *ᵥ (↑) ∘ x‖ < R := by
  obtain ⟨b, b_eq⟩ : ∃ b : Basis ι ℝ (ι → ℝ), ⇑b = A.col :=
    ⟨basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_cols_of_det_ne_zero ne)
      (by simp), by simp⟩
  have volume_lt : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (ι → ℝ) <
      volume (Metric.ball (0 : ι → ℝ) R) := by
    rw [← A.det_transpose] at lt
    rw [ZSpan.volume_fundamentalDomain, Real.volume_pi_ball _ hR, b_eq,
      ENNReal.lt_ofReal_iff_toReal_lt (by finiteness)]
    simpa [mul_pow, mul_comm (2 ^ _ : ℝ), -det_transpose] using! lt
  have : Countable (span ℤ (.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (span ℤ (.range b)))
  obtain ⟨⟨y, mem⟩, y_ne, small⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) (by simp) (convex_ball 0 R) volume_lt
  obtain ⟨x, rfl⟩ : ∃ x : ι → ℤ, A *ᵥ (↑) ∘ x = y := by
    simpa [mem_span_range_iff_exists_fun, b_eq, funext_iff, mulVec, dotProduct, mul_comm] using mem
  exact ⟨x, fun zero ↦ y_ne (by simp [zero]), mem_ball_zero_iff.1 small⟩

namespace Matrix

open Submodule

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {R : ℝ}

open Topology in
open scoped MatrixOrder in
theorem PosSemidef.pow_le_det (hA : A.PosSemidef) (hR : 0 < R)
    (long : ∀ x : ι → ℤ, x ≠ 0 → Fintype.card ι * R ≤ (↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x) :
    R ^ Fintype.card ι ≤ A.det := by
  by_contra! lt
  have near : ∀ᶠ ε in 𝓝 (0 : ℝ), (A + ε • 1).det < R ^ Fintype.card ι :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  obtain ⟨ε, ε_pos, lt⟩ := near.exists_gt
  have scalar : (ε • 1 : Matrix ι ι ℝ).PosDef := .smul .one ε_pos
  have posDef : (A + ε • 1).PosDef := .posSemidef_add hA scalar
  obtain ⟨M, hM : A + ε • 1 = Mᵀ * M⟩ :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.1 posDef.posSemidef.nonneg
  have det_lt : |M.det| < √R ^ Fintype.card ι :=
    abs_lt_of_sq_lt_sq (by simpa [hM, ← sq, pow_right_comm _ _ 2, hR.le] using lt) (by positivity)
  obtain ⟨x, ne, small⟩ : ∃ x : ι → ℤ, x ≠ 0 ∧ ‖M *ᵥ (↑) ∘ x‖ < √R :=
    exists_ne_zero_norm_mulVec_lt (by simpa [hM] using posDef.det_pos.ne') (by positivity) det_lt
  set y := M *ᵥ (↑) ∘ x
  have entry (i) : |y i| ≤ √R := (norm_le_pi_norm y i).trans small.le
  refine (long x ne).not_gt ?_
  calc _ < (↑) ∘ x ⬝ᵥ (A + ε • 1) *ᵥ (↑) ∘ x := by
        simpa [add_mulVec] using scalar.dotProduct_mulVec_pos (x := (↑) ∘ x)
          (by simpa [funext_iff] using ne)
    _ = y ⬝ᵥ y := by rw [hM, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    _ ≤ _ := by simpa [hR.le] using le_of_abs_le (abs_dotProduct_le_card_mul entry entry)

theorem PosDef.exists_dotProduct_eq_one_inv_lt [Nonempty ι] (hA : A.PosDef) (hR : 0 < R)
    (long : ∀ x : ι → ℤ, x ≠ 0 → Fintype.card ι * (2 * R) ≤ (↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x) :
    ∃ x u : ι → ℤ, x ⬝ᵥ u = 1 ∧ (↑) ∘ x ⬝ᵥ A⁻¹ *ᵥ (↑) ∘ x < Fintype.card ι * R⁻¹ := by
  have inverse := hA.inv.posSemidef
  obtain ⟨y, ne, short⟩ :
      ∃ y : ι → ℤ, y ≠ 0 ∧ (↑) ∘ y ⬝ᵥ A⁻¹ *ᵥ (↑) ∘ y < Fintype.card ι * R⁻¹ := by
    by_contra! inverse_long
    refine (inverse.pow_le_det (by positivity) inverse_long).not_gt ?_
    calc A⁻¹.det = A.det⁻¹ := by simp
      _ ≤ (2 * R)⁻¹ ^ Fintype.card ι := by
        grw [← hA.posSemidef.pow_le_det (by positivity) long, inv_pow]
      _ < R⁻¹ ^ Fintype.card ι := by
        gcongr
        simp [hR]
  obtain ⟨d, x, u, rfl, one⟩ := Int.exists_eq_smul_dotProduct_eq_one (Classical.arbitrary ι) y
  have one_le : (1 : ℝ) ≤ d * d :=
    mod_cast Int.add_one_le_of_lt (mul_self_pos.2 (left_ne_zero_of_smul ne))
  have cast_eq : ((↑) ∘ (d • x) : ι → ℝ) = (d : ℝ) • (↑) ∘ x := funext (by simp)
  refine ⟨x, u, one, short.trans_le' ?_⟩
  simpa [cast_eq, mulVec_smul, mul_assoc, -zsmul_eq_mul] using
    le_mul_of_one_le_left (inverse.dotProduct_mulVec_nonneg ((↑) ∘ x)) one_le

theorem PosSemidef.exists_zsmul_mem_span (hA : A.PosSemidef)
    (long : ∀ x : ι → ℤ, x ≠ 0 → Fintype.card ι ≤ (↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x) :
    ∃ d : ℤ, d ≠ 0 ∧
      ∀ z, d • z ∈ span ℤ {x : ι → ℤ | (↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x ≤ 2 * A.det * Fintype.card ι} := by
  set S := {x : ι → ℤ | (↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x ≤ 2 * A.det * Fintype.card ι}
  suffices span ℝ ((fun x ↦ ((↑) ∘ x : ι → ℝ)) '' S) = ⊤ by
    obtain ⟨b, hb⟩ := (Pi.basisFun ℝ ι).exists_forall_mem_of_span_eq_top this
    choose x mem eq using hb
    let X := (of x)ᵀ
    have unit : IsUnit (X.map ((↑) : ℤ → ℝ)) :=
      linearIndependent_col_iff_isUnit.1 (funext eq ▸ b.linearIndependent :)
    exact ⟨X.det, by simpa [isUnit_iff_isUnit_det, ← Int.cast_det] using unit,
      fun z ↦ span_mono (Set.range_subset_iff.2 mem) (X.range_mulVecLin.le ⟨_, X.mulVec_cramer z⟩)⟩
  have one_le : 1 ≤ A.det := by simpa using hA.pow_le_det one_pos (by simpa)
  have posDef : A.PosDef := hA.posDef_iff_det_ne_zero.2 (by positivity)
  by_contra ne_top
  obtain ⟨φ, φ_ne, le_ker⟩ := exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ne_top)
  obtain ⟨u, rfl⟩ := (dotProductEquiv ℝ ι).surjective φ
  obtain ⟨v, rfl : A *ᵥ v = u⟩ := mulVec_surjective_iff_isUnit.2 posDef.isUnit u
  have pos : 0 < v ⬝ᵥ A *ᵥ v := posDef.dotProduct_mulVec_pos fun zero ↦ φ_ne (by simp [zero])
  let t := (2 * A.det)⁻¹
  have t_le : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let c := (t - 1) / (v ⬝ᵥ A *ᵥ v)
  let B := A + c • vecMulVec (A *ᵥ v) (A *ᵥ v)
  have value (y) : y ⬝ᵥ B *ᵥ y = y ⬝ᵥ A *ᵥ y + c * (y ⬝ᵥ A *ᵥ v) ^ 2 := by
    simp [B, add_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_comm _ y, sq]
  have lower (y) : t * (y ⬝ᵥ A *ᵥ y) ≤ y ⬝ᵥ B *ᵥ y := by
    rw [value, ← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ pos]
    nlinarith [hA.dotProduct_mulVec_sq_le y v]
  have det_eq := calc
    B.det = (A * (1 + vecMulVec (c • v) (A *ᵥ v))).det := by simp [B, mul_add, mul_vecMulVec]
    _ = 2⁻¹ := by
        rw [det_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
        simp [c, t, dotProduct_comm _ v, field]
  have hB : B.PosSemidef := .of_dotProduct_mulVec_nonneg (hA.1.add (by simp [IsHermitian]))
    fun y ↦ (mul_nonneg (by positivity) (hA.dotProduct_mulVec_nonneg y)).trans (lower y)
  refine (hB.pow_le_det one_pos fun x ne ↦ ?_).not_gt (by norm_num [det_eq])
  obtain small | large := le_total ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x) (2 * A.det * Fintype.card ι)
  · have orthogonal : A *ᵥ v ⬝ᵥ (↑) ∘ x = 0 := le_ker (subset_span ⟨x, small, rfl⟩)
    simpa [value, dotProduct_comm _ (A *ᵥ v), orthogonal] using long x ne
  · grw [← lower, ← large, inv_mul_cancel_left₀ (by positivity), mul_one]

end Matrix
