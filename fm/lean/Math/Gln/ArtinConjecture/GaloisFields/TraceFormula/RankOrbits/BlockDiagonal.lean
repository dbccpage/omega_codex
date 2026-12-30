import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.AdelicStabiliser
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
section ring
variable {R : Type} [CommRing R] {N r : ℕ}

def dgM (N : ℕ) (U V : Matrix (Fin r) (Fin r) R) : Matrix (Fin N) (Fin N) R := of fun i j =>
  if h : i.val < r ∧ j.val < r then U ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
  else if h' : N - r ≤ i.val ∧ N - r ≤ j.val then V ⟨i.val - (N - r), by omega⟩ ⟨j.val - (N - r), by omega⟩
  else if i = j then 1 else 0

def adb (N : ℕ) (P Q : Matrix (Fin r) (Fin r) R) : Matrix (Fin N) (Fin N) R := of fun i j =>
  if h : i.val < r ∧ N - r ≤ j.val then P ⟨i.val, h.1⟩ ⟨j.val - (N - r), by omega⟩
  else if h' : N - r ≤ i.val ∧ j.val < r then Q ⟨i.val - (N - r), by omega⟩ ⟨j.val, h'.2⟩
  else if r ≤ i.val ∧ i.val < N - r ∧ i = j then 1 else 0

theorem blockDiagonalMatrix_top_row (hN : 2 * r < N) (U V : Matrix (Fin r) (Fin r) R) (i l : Fin N) (hi : i.val < r) :
    dgM N U V i l = if h : l.val < r then U ⟨i.val, hi⟩ ⟨l.val, h⟩ else 0 := by
  simp only [dgM, of_apply]
  by_cases h : l.val < r
  · rw [dif_pos ⟨hi, h⟩, dif_pos h]
  · rw [dif_neg (fun e => h e.2), dif_neg (by omega), dif_neg h, if_neg (fun e => by subst e; exact h hi)]

theorem blockDiagonalMatrix_bottom_row (hN : 2 * r < N) (U V : Matrix (Fin r) (Fin r) R) (i l : Fin N) (hi : N - r ≤ i.val) :
    dgM N U V i l = if h : N - r ≤ l.val then V ⟨i.val - (N - r), by omega⟩ ⟨l.val - (N - r), by omega⟩ else 0 := by
  simp only [dgM, of_apply]
  by_cases h : N - r ≤ l.val
  · rw [dif_neg (by omega), dif_pos ⟨hi, h⟩, dif_pos h]
  · rw [dif_neg (by omega), dif_neg (fun e => h e.2), dif_neg h, if_neg (fun e => by subst e; exact h hi)]

theorem blockDiagonalMatrix_middle_row (hN : 2 * r < N) (U V : Matrix (Fin r) (Fin r) R) (i l : Fin N) (hi1 : r ≤ i.val) (hi2 : i.val < N - r) :
    dgM N U V i l = if i = l then 1 else 0 := by
  simp only [dgM, of_apply]
  rw [dif_neg (by omega), dif_neg (by omega)]

theorem blockDiagonalMatrix_middle_col (hN : 2 * r < N) (U V : Matrix (Fin r) (Fin r) R) (l j : Fin N) (hj1 : r ≤ j.val) (hj2 : j.val < N - r) :
    dgM N U V l j = if l = j then 1 else 0 := by
  simp only [dgM, of_apply]
  rw [dif_neg (by omega), dif_neg (by omega)]

theorem blockAntidiagonal_top_row (hN : 2 * r < N) (P Q : Matrix (Fin r) (Fin r) R) (i l : Fin N) (hi : i.val < r) :
    adb N P Q i l = if h : N - r ≤ l.val then P ⟨i.val, hi⟩ ⟨l.val - (N - r), by omega⟩ else 0 := by
  simp only [adb, of_apply]
  by_cases h : N - r ≤ l.val
  · rw [dif_pos ⟨hi, h⟩, dif_pos h]
  · rw [dif_neg (fun e => h e.2), dif_neg (by omega), dif_neg h, if_neg (by omega)]

theorem blockAntidiagonal_bottom_row (hN : 2 * r < N) (P Q : Matrix (Fin r) (Fin r) R) (i l : Fin N) (hi : N - r ≤ i.val) :
    adb N P Q i l = if h : l.val < r then Q ⟨i.val - (N - r), by omega⟩ ⟨l.val, h⟩ else 0 := by
  simp only [adb, of_apply]
  by_cases h : l.val < r
  · rw [dif_neg (by omega), dif_pos ⟨hi, h⟩, dif_pos h]
  · rw [dif_neg (by omega), dif_neg (fun e => h e.2), dif_neg h, if_neg (by omega)]

theorem blockAntidiagonal_middle_row (hN : 2 * r < N) (P Q : Matrix (Fin r) (Fin r) R) (i l : Fin N) (hi1 : r ≤ i.val) (hi2 : i.val < N - r) :
    adb N P Q i l = if i = l then 1 else 0 := by
  simp only [adb, of_apply]
  rw [dif_neg (by omega), dif_neg (by omega)]
  by_cases e : i = l
  · rw [if_pos ⟨hi1, hi2, e⟩, if_pos e]
  · rw [if_neg (fun hh => e hh.2.2), if_neg e]

theorem blockDiagonalMatrix_mul (hN : 2 * r < N) (U V U' V' : Matrix (Fin r) (Fin r) R) :
    dgM N U V * dgM N U' V' = dgM N (U * U') (V * V') := by
  refine Matrix.ext fun i j => ?_
  by_cases hi : i.val < r
  · rw [mul_apply, sum_fin_eq_sum_first_of_eq_zero (r := r) (by omega) _ (fun l hl => by rw [blockDiagonalMatrix_top_row hN U V i l hi, dif_neg (by omega), zero_mul]),
      blockDiagonalMatrix_top_row hN _ _ i j hi]
    by_cases hj : j.val < r
    · rw [dif_pos hj, mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [blockDiagonalMatrix_top_row hN U V i _ hi, dif_pos l.isLt, blockDiagonalMatrix_top_row hN U' V' _ j l.isLt, dif_pos hj]
    · rw [dif_neg hj]
      exact Finset.sum_eq_zero fun l _ => by rw [blockDiagonalMatrix_top_row hN U' V' _ j l.isLt, dif_neg hj, mul_zero]
  by_cases hi2 : N - r ≤ i.val
  · rw [mul_apply, sum_fin_eq_sum_last_of_eq_zero (r := r) (by omega) _ (fun l hl => by rw [blockDiagonalMatrix_bottom_row hN U V i l hi2, dif_neg (by omega), zero_mul]),
      blockDiagonalMatrix_bottom_row hN _ _ i j hi2]
    by_cases hj : N - r ≤ j.val
    · rw [dif_pos hj, mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [blockDiagonalMatrix_bottom_row hN U V i _ hi2, dif_pos (Nat.le_add_right _ _), blockDiagonalMatrix_bottom_row hN U' V' _ j (Nat.le_add_right _ _), dif_pos hj]
      have e : (⟨N - r + l.val - (N - r), by omega⟩ : Fin r) = l := Fin.ext (by simp)
      rw [e]
    · rw [dif_neg hj]
      exact Finset.sum_eq_zero fun l _ => by rw [blockDiagonalMatrix_bottom_row hN U' V' _ j (Nat.le_add_right _ _), dif_neg hj, mul_zero]
  · rw [mul_singleR _ _ i j i (fun l hl => by rw [blockDiagonalMatrix_middle_row hN U V i l (by omega) (by omega), if_neg (Ne.symm hl), zero_mul]),
      blockDiagonalMatrix_middle_row hN U V i i (by omega) (by omega), if_pos rfl, one_mul, blockDiagonalMatrix_middle_row hN _ _ i j (by omega) (by omega),
      blockDiagonalMatrix_middle_row hN _ _ i j (by omega) (by omega)]

theorem adb_mul_dgM (hN : 2 * r < N) (P Q U V : Matrix (Fin r) (Fin r) R) :
    adb N P Q * dgM N U V = adb N (P * V) (Q * U) := by
  refine Matrix.ext fun i j => ?_
  by_cases hi : i.val < r
  · rw [mul_apply, sum_fin_eq_sum_last_of_eq_zero (r := r) (by omega) _ (fun l hl => by rw [blockAntidiagonal_top_row hN P Q i l hi, dif_neg (by omega), zero_mul]),
      blockAntidiagonal_top_row hN _ _ i j hi]
    by_cases hj : N - r ≤ j.val
    · rw [dif_pos hj, mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [blockAntidiagonal_top_row hN P Q i _ hi, dif_pos (Nat.le_add_right _ _), blockDiagonalMatrix_bottom_row hN U V _ j (Nat.le_add_right _ _), dif_pos hj]
      have e : (⟨N - r + l.val - (N - r), by omega⟩ : Fin r) = l := Fin.ext (by simp)
      rw [e]
    · rw [dif_neg hj]
      exact Finset.sum_eq_zero fun l _ => by rw [blockDiagonalMatrix_bottom_row hN U V _ j (Nat.le_add_right _ _), dif_neg hj, mul_zero]
  by_cases hi2 : N - r ≤ i.val
  · rw [mul_apply, sum_fin_eq_sum_first_of_eq_zero (r := r) (by omega) _ (fun l hl => by rw [blockAntidiagonal_bottom_row hN P Q i l hi2, dif_neg (by omega), zero_mul]),
      blockAntidiagonal_bottom_row hN _ _ i j hi2]
    by_cases hj : j.val < r
    · rw [dif_pos hj, mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [blockAntidiagonal_bottom_row hN P Q i _ hi2, dif_pos l.isLt, blockDiagonalMatrix_top_row hN U V _ j l.isLt, dif_pos hj]
    · rw [dif_neg hj]
      exact Finset.sum_eq_zero fun l _ => by rw [blockDiagonalMatrix_top_row hN U V _ j l.isLt, dif_neg hj, mul_zero]
  · rw [mul_singleR _ _ i j i (fun l hl => by rw [blockAntidiagonal_middle_row hN P Q i l (by omega) (by omega), if_neg (Ne.symm hl), zero_mul]),
      blockAntidiagonal_middle_row hN P Q i i (by omega) (by omega), if_pos rfl, one_mul, blockDiagonalMatrix_middle_row hN _ _ i j (by omega) (by omega),
      blockAntidiagonal_middle_row hN _ _ i j (by omega) (by omega)]

theorem dgM_mul_adb (hN : 2 * r < N) (U V P Q : Matrix (Fin r) (Fin r) R) :
    dgM N U V * adb N P Q = adb N (U * P) (V * Q) := by
  refine Matrix.ext fun i j => ?_
  by_cases hi : i.val < r
  · rw [mul_apply, sum_fin_eq_sum_first_of_eq_zero (r := r) (by omega) _ (fun l hl => by rw [blockDiagonalMatrix_top_row hN U V i l hi, dif_neg (by omega), zero_mul]),
      blockAntidiagonal_top_row hN _ _ i j hi]
    by_cases hj : N - r ≤ j.val
    · rw [dif_pos hj, mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [blockDiagonalMatrix_top_row hN U V i _ hi, dif_pos l.isLt, blockAntidiagonal_top_row hN P Q _ j l.isLt, dif_pos hj]
    · rw [dif_neg hj]
      exact Finset.sum_eq_zero fun l _ => by rw [blockAntidiagonal_top_row hN P Q _ j l.isLt, dif_neg hj, mul_zero]
  by_cases hi2 : N - r ≤ i.val
  · rw [mul_apply, sum_fin_eq_sum_last_of_eq_zero (r := r) (by omega) _ (fun l hl => by rw [blockDiagonalMatrix_bottom_row hN U V i l hi2, dif_neg (by omega), zero_mul]),
      blockAntidiagonal_bottom_row hN _ _ i j hi2]
    by_cases hj : j.val < r
    · rw [dif_pos hj, mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [blockDiagonalMatrix_bottom_row hN U V i _ hi2, dif_pos (Nat.le_add_right _ _), blockAntidiagonal_bottom_row hN P Q _ j (Nat.le_add_right _ _), dif_pos hj]
      have e : (⟨N - r + l.val - (N - r), by omega⟩ : Fin r) = l := Fin.ext (by simp)
      rw [e]
    · rw [dif_neg hj]
      exact Finset.sum_eq_zero fun l _ => by rw [blockAntidiagonal_bottom_row hN P Q _ j (Nat.le_add_right _ _), dif_neg hj, mul_zero]
  · rw [mul_singleR _ _ i j i (fun l hl => by rw [blockDiagonalMatrix_middle_row hN U V i l (by omega) (by omega), if_neg (Ne.symm hl), zero_mul]),
      blockDiagonalMatrix_middle_row hN U V i i (by omega) (by omega), if_pos rfl, one_mul, blockAntidiagonal_middle_row hN _ _ i j (by omega) (by omega),
      blockAntidiagonal_middle_row hN _ _ i j (by omega) (by omega)]

theorem antidiagBlock_mul_antidiagBlock (hN : 2 * r < N) (P Q P' Q' : Matrix (Fin r) (Fin r) R) :
    adb N P Q * adb N P' Q' = dgM N (P * Q') (Q * P') := by
  refine Matrix.ext fun i j => ?_
  by_cases hi : i.val < r
  · rw [mul_apply, sum_fin_eq_sum_last_of_eq_zero (r := r) (by omega) _ (fun l hl => by rw [blockAntidiagonal_top_row hN P Q i l hi, dif_neg (by omega), zero_mul]),
      blockDiagonalMatrix_top_row hN _ _ i j hi]
    by_cases hj : j.val < r
    · rw [dif_pos hj, mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [blockAntidiagonal_top_row hN P Q i _ hi, dif_pos (Nat.le_add_right _ _), blockAntidiagonal_bottom_row hN P' Q' _ j (Nat.le_add_right _ _), dif_pos hj]
      have e : (⟨N - r + l.val - (N - r), by omega⟩ : Fin r) = l := Fin.ext (by simp)
      rw [e]
    · rw [dif_neg hj]
      exact Finset.sum_eq_zero fun l _ => by rw [blockAntidiagonal_bottom_row hN P' Q' _ j (Nat.le_add_right _ _), dif_neg hj, mul_zero]
  by_cases hi2 : N - r ≤ i.val
  · rw [mul_apply, sum_fin_eq_sum_first_of_eq_zero (r := r) (by omega) _ (fun l hl => by rw [blockAntidiagonal_bottom_row hN P Q i l hi2, dif_neg (by omega), zero_mul]),
      blockDiagonalMatrix_bottom_row hN _ _ i j hi2]
    by_cases hj : N - r ≤ j.val
    · rw [dif_pos hj, mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [blockAntidiagonal_bottom_row hN P Q i _ hi2, dif_pos l.isLt, blockAntidiagonal_top_row hN P' Q' _ j l.isLt, dif_pos hj]
    · rw [dif_neg hj]
      exact Finset.sum_eq_zero fun l _ => by rw [blockAntidiagonal_top_row hN P' Q' _ j l.isLt, dif_neg hj, mul_zero]
  · rw [mul_singleR _ _ i j i (fun l hl => by rw [blockAntidiagonal_middle_row hN P Q i l (by omega) (by omega), if_neg (Ne.symm hl), zero_mul]),
      blockAntidiagonal_middle_row hN P Q i i (by omega) (by omega), if_pos rfl, one_mul, blockAntidiagonal_middle_row hN _ _ i j (by omega) (by omega),
      blockDiagonalMatrix_middle_row hN _ _ i j (by omega) (by omega)]

theorem blockDiagonalMatrix_one (hN : 2 * r < N) : dgM N (1 : Matrix (Fin r) (Fin r) R) 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [dgM, of_apply]
  split_ifs with h1 h2 h3
  · by_cases e : i = j
    · subst e; simp
    · rw [one_apply_ne (by simp [Fin.ext_iff]; intro h; exact e (Fin.ext h)), one_apply_ne e]
  · by_cases e : i = j
    · subst e; simp
    · rw [one_apply_ne (by simp [Fin.ext_iff]; omega), one_apply_ne e]
  · subst h3; simp
  · rw [one_apply_ne h3]

theorem map_blockDiagonalMatrix (f : R →+* R) (U V : Matrix (Fin r) (Fin r) R) : (dgM N U V).map f = dgM N (U.map f) (V.map f) := by
  refine Matrix.ext fun i j => ?_
  simp only [dgM, of_apply, map_apply]
  split_ifs <;> simp

end ring
end ArtinGaloisProofs.RankOrbits
