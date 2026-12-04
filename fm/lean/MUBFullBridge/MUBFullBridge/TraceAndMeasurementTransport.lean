import MUBFullBridge.ExteriorPerturbation

/-!
# Transport of the measurement and trace rows

The selected measurement matrix is a restriction of the fixed twenty rows
composed with the second exterior power. The physical trace uses the six
coordinates joining the top and bottom complex blocks. All matrix norms below
are Euclidean operator norms.
-/
namespace MUBFullBridge.ExteriorPerturbation
open scoped Matrix.Norms.L2Operator
open WithLp
noncomputable section

/-- Select rows without increasing the Euclidean operator norm. -/
theorem selected_norm_le {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] (M : Matrix ι κ ℂ) (e : μ ↪ ι) :
    ‖M.submatrix e id‖ ≤ ‖M‖ := by
  classical
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M)
  intro x
  change ‖(M.submatrix e id).toEuclideanLin x‖ ≤ _
  refine le_trans ?_ (M.l2_opNorm_mulVec x)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq]
  let f (i : ι) : ℝ := ‖(M.toEuclideanLin x) i‖^2
  change (∑ i, f (e i)) ≤ ∑ i, f i
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- The six-by-six block-position trace, as a single row on the 66 minors. -/
def traceMatrix : Matrix (Fin 1) (Pair 12) ℂ := fun _ p =>
  if p.val.1.val < 6 ∧ p.val.2.val = p.val.1.val + 6 then 1 else 0

theorem traceMatrix_norm_le : ‖traceMatrix‖ ≤ 3 := by
  have hgram : traceMatrix * traceMatrix.conjTranspose = (6: ℂ) • 1 := by
    ext i j
    fin_cases i; fin_cases j
    change (∑ p : Pair 12, traceMatrix 0 p * star (traceMatrix 0 p)) = _
    let f (p : Pair 12) : Bool := decide (p.val.1.val < 6 ∧ p.val.2.val = p.val.1.val + 6)
    have h (p : Pair 12) : traceMatrix 0 p * star (traceMatrix 0 p) =
        ((if f p then 1 else 0 : Nat) : ℂ) := by
      by_cases hp : p.val.1.val < 6 ∧ p.val.2.val = p.val.1.val + 6 <;> simp [f, traceMatrix, hp]
    rw [Finset.sum_congr rfl (fun p _ => h p), ← Nat.cast_sum]
    have hc : (∑ p : Pair 12, if f p then 1 else 0 : Nat) = 6 := by decide +kernel
    simp [hc]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self traceMatrix.conjTranspose
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, hgram, norm_smul, norm_one, mul_one] at h
  norm_num at h
  nlinarith only [h, norm_nonneg traceMatrix]

private theorem product_change {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (A B : Matrix ι κ ℂ) (X Y : Matrix κ μ ℂ) :
    ‖A*X - B*Y‖ ≤ ‖A‖ * ‖X-Y‖ + ‖A-B‖ * ‖Y‖ := by
  rw [show A*X-B*Y = A*(X-Y)+(A-B)*Y by rw [Matrix.mul_sub, Matrix.sub_mul]; abel]
  exact (norm_add_le _ _).trans (add_le_add (Matrix.l2_opNorm_mul ..) (Matrix.l2_opNorm_mul ..))

/-- The common change of the exterior square of the two bra-kernel bases. -/
theorem changed_wedge {m n : Nat} (W U : Matrix (Fin m) (Fin n) ℂ)
    {w e : ℝ} (hw : ‖W‖ ≤ w) (he : ‖U-W‖ ≤ e) :
    ‖exteriorMatrix U - exteriorMatrix W‖ ≤ e * (2*w+e) := by
  have hu := norm_le_norm_sub_add U W
  calc
    _ ≤ _ := exteriorMatrix_norm_sub U W
    _ ≤ (2*w+e)*e := mul_le_mul (by linarith) he (norm_nonneg _) (by linarith [norm_nonneg W, norm_nonneg (U-W)])
    _ = _ := mul_comm _ _

/-- Bound the selected physical measurement error for any proposed and corrected
kernel basis. The comparison is with the rounded twenty-row matrix on the same
28-coordinate input. Cost is the change in its Euclidean output. -/
theorem measured_rows_change (F G : Matrix (Fin 20) (Pair 12) ℂ)
    (W U : Matrix (Fin 12) (Fin 8) ℂ) (H : Matrix (Fin 20) (Pair 8) ℂ)
    (sel : Fin 16 ↪ Fin 20) {w e : ℝ} (hw : ‖W‖ ≤ w) (he : ‖U-W‖ ≤ e)
    (hF : ‖F‖ ≤ 6) (hG : ‖F-G‖ ≤ 39/100000000000000)
    (hH : ‖G * exteriorMatrix W - H‖ ≤ 17/100000000000000) :
    ‖(F * exteriorMatrix U - H).submatrix sel id‖ ≤
      6*e*(2*w+e) + (39*w^2+17)/100000000000000 := by
  apply (selected_norm_le _ _).trans
  have hsplit := norm_add_le (F * exteriorMatrix U - G * exteriorMatrix W) (G * exteriorMatrix W - H)
  rw [sub_add_sub_cancel] at hsplit
  have hprod := product_change F G (exteriorMatrix U) (exteriorMatrix W)
  have hmul := mul_le_mul hF (changed_wedge W U hw he) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 6)
  have hw2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hpad := mul_le_mul hG ((exteriorMatrix_norm W).trans hw2)
    (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 39/100000000000000)
  linarith only [hsplit, hprod, hmul, hpad, hH]

/-- The deposited trace perturbation includes the effect of both corrected
bases and the single rounding of the final twelve complex coefficients. -/
theorem trace_row_change (W U : Matrix (Fin 12) (Fin 8) ℂ)
    (V Y : Matrix (Pair 8) (Fin 12) ℂ) (T : Matrix (Fin 1) (Fin 12) ℂ)
    {w e v d : ℝ} (hw : ‖W‖ ≤ w) (he : ‖U-W‖ ≤ e) (hv : ‖V‖ ≤ v) (hd : ‖Y-V‖ ≤ d)
    (hround : ‖traceMatrix * (exteriorMatrix W * V) - T‖ ≤ 5/(2*100000000000000)) :
    ‖traceMatrix * (exteriorMatrix U * Y) - T‖ ≤
      3*(e*(2*w+e)*(v+d)+w^2*d) + 5/(2*100000000000000) := by
  have hy : ‖Y‖ ≤ v+d := by linarith [norm_le_norm_sub_add Y V]
  have hdiff : exteriorMatrix U * Y - exteriorMatrix W * V =
      (exteriorMatrix U - exteriorMatrix W)*Y + exteriorMatrix W*(Y-V) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  have hprod : ‖exteriorMatrix U * Y - exteriorMatrix W * V‖ ≤ e*(2*w+e)*(v+d)+w^2*d := by
    rw [hdiff]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (Matrix.l2_opNorm_mul ..).trans
      exact mul_le_mul (changed_wedge W U hw he) hy (norm_nonneg _)
        ((norm_nonneg _).trans (changed_wedge W U hw he))
    · apply (Matrix.l2_opNorm_mul ..).trans
      exact mul_le_mul ((exteriorMatrix_norm W).trans (pow_le_pow_left₀ (norm_nonneg _) hw 2))
        hd (norm_nonneg _) (sq_nonneg _)
  have hsplit := norm_add_le
    (traceMatrix * ((exteriorMatrix U*Y)-(exteriorMatrix W*V))) (traceMatrix*(exteriorMatrix W*V)-T)
  rw [Matrix.mul_sub, sub_add_sub_cancel] at hsplit
  have hh := (Matrix.l2_opNorm_mul traceMatrix (exteriorMatrix U*Y-exteriorMatrix W*V)).trans
    (mul_le_mul traceMatrix_norm_le hprod (norm_nonneg _) (by norm_num))
  rw [Matrix.mul_sub] at hh
  exact hsplit.trans (add_le_add hh hround)

#print axioms measured_rows_change
#print axioms trace_row_change
end
end MUBFullBridge.ExteriorPerturbation
