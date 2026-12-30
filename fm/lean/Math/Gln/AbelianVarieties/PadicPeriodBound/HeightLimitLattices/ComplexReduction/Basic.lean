import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.LawStatements

open Matrix
noncomputable section
namespace HeightLimitLattices
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem euclideanForm_apply (x : ι → ℝ) : euc ι x = ∑ i, x i ^ 2 := by simp [euc, QuadraticMap.sum_apply, sq]
theorem euclideanForm_nonneg (x : ι → ℝ) : 0 ≤ euc ι x := by rw [euclideanForm_apply]; positivity
theorem euclideanForm_posDef : (euc ι).PosDef := fun x hx => by
  rw [euclideanForm_apply]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
omit [Fintype κ] in
@[simp] theorem pull_apply (a : Matrix κ ι ℝ) (Q : Form κ) (x) : pull a Q x = Q (a *ᵥ x) := rfl
@[simp] theorem normSqForm_apply (a : Matrix κ ι ℝ) (x) : normSqForm a x = euc κ (a *ᵥ x) := rfl
omit [Fintype ι] [Fintype κ] in
@[simp] theorem orthogonalSumForm_apply (Q : Form ι) (Q' : Form κ) (x) :
    orthogonalSumForm Q Q' x = Q (fun i => x (.inl i)) + Q' (fun k => x (.inr k)) := rfl
theorem euclideanForm_sum_type (x : ι ⊕ κ → ℝ) : euc (ι ⊕ κ) x = euc ι (fun i => x (.inl i)) + euc κ (fun k => x (.inr k)) := by
  simp [euclideanForm_apply, Fintype.sum_sum_type]
omit [Fintype ι] in
theorem add_le_two {Q : Form ι} (h : ∀ x, 0 ≤ Q x) (x y) : Q (x + y) ≤ 2 * Q x + 2 * Q y := by
  have h₁ := QuadraticMap.map_add Q x y
  have h₂ := QuadraticMap.map_add Q x (-y)
  rw [QuadraticMap.polar_neg_right, QuadraticMap.map_neg] at h₂
  linarith [h (x + -y)]
omit [Fintype ι] in
theorem sub_le_two {Q : Form ι} (h : ∀ x, 0 ≤ Q x) (x y) : Q (x - y) ≤ 2 * Q x + 2 * Q y := by
  simpa [sub_eq_add_neg, QuadraticMap.map_neg] using add_le_two h x (-y)
omit [Fintype ι] in
theorem posDef_add {Q q : Form ι} (h : Q.PosDef) (h' : ∀ x, 0 ≤ q x) : (Q + q).PosDef :=
  fun x hx => add_pos_of_pos_of_nonneg (h x hx) (h' x)
omit [Fintype ι] [Fintype κ] in
theorem posDef_orthogonalSumForm {Q : Form ι} {Q' : Form κ} (h : Q.PosDef) (h' : Q'.PosDef) : (orthogonalSumForm Q Q').PosDef := by
  intro x hx
  rw [orthogonalSumForm_apply]
  obtain ⟨i | k, hi⟩ := Function.ne_iff.1 hx
  · exact add_pos_of_pos_of_nonneg (h _ (Function.ne_iff.2 ⟨i, hi⟩)) (h'.nonneg _)
  · exact add_pos_of_nonneg_of_pos (h.nonneg _) (h' _ (Function.ne_iff.2 ⟨k, hi⟩))
omit [Fintype ι] [Fintype μ] in
theorem re_mul (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) : re (s * t) = re s * re t :=
  Matrix.map_mul (f := Rat.castHom ℝ)
omit [Fintype ι] in
@[simp] theorem re_one [DecidableEq ι] : re (1 : Matrix ι ι ℚ) = 1 := Matrix.map_one _ (by simp) (by simp)
theorem log_nonneg' (m : ℕ) : 0 ≤ Real.log (2 * m + 2) :=
  Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
theorem mu_nonneg (m : ℕ) : 0 ≤ mu m := mul_nonneg (Nat.cast_nonneg m) (log_nonneg' m)
theorem mu_mono {m n : ℕ} (h : m ≤ n) : mu m ≤ mu n := by
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  exact mul_le_mul this (Real.log_le_log (by positivity) (by linarith)) (log_nonneg' m) (Nat.cast_nonneg n)
theorem le_mu (m : ℕ) : (m : ℝ) ≤ mu m := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp [mu]
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast h
  refine le_mul_of_one_le_right (by linarith) ?_
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]
theorem mu_two_mul (m : ℕ) : mu (2 * m) ≤ 4 * mu m := by
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have : Real.log (2 * (2 * m) + 2) ≤ 2 * Real.log (2 * m + 2) := by
    rw [two_mul (Real.log _), ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  simp only [mu]; push_cast; nlinarith
theorem mu_add_le (m n : ℕ) : mu (m + n) ≤ 4 * (mu m + mu n) := by
  rcases le_total m n with h | h
  · linarith [mu_mono (show m + n ≤ 2 * n by omega), mu_two_mul n, mu_nonneg m]
  · linarith [mu_mono (show m + n ≤ 2 * m by omega), mu_two_mul m, mu_nonneg n]
theorem errorTerm_nonneg {h : ℝ} (h0 : 0 ≤ h) (m : ℕ) : 0 ≤ er h m := add_nonneg (by positivity) (mu_nonneg m)
theorem mu_le_errorTerm {h : ℝ} (h0 : 0 ≤ h) (m : ℕ) : mu m ≤ er h m := le_add_of_nonneg_left (by positivity)

end HeightLimitLattices
