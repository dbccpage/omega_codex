import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Basic

open Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations
variable {ι ι' κ κ' : Type}

theorem cols_mulVec [Fintype ι] [Fintype ι'] (a : Matrix κ ι ℝ) (b : Matrix κ ι' ℝ) (x : ι ⊕ ι' → ℝ) :
    fromCols a b *ᵥ x = a *ᵥ (fun i => x (.inl i)) + b *ᵥ (fun i => x (.inr i)) := by
  ext k; simp [mulVec, dotProduct, Fintype.sum_sum_type]
theorem re_cols [Fintype ι] [Fintype ι'] (a : Matrix κ ι ℚ) (b : Matrix κ ι' ℚ) (x : ι ⊕ ι' → ℝ) :
    re (fromCols a b) *ᵥ x = re a *ᵥ (fun i => x (.inl i)) + re b *ᵥ (fun i => x (.inr i)) := by
  ext k; simp [mulVec, dotProduct, Fintype.sum_sum_type, re]
theorem re_rows_inl [Fintype ι] (a : Matrix κ ι ℚ) (b : Matrix κ' ι ℚ) (x : ι → ℝ) :
    (fun k => (re (fromRows a b) *ᵥ x) (.inl k)) = re a *ᵥ x := rfl
theorem re_rows_inr [Fintype ι] (a : Matrix κ ι ℚ) (b : Matrix κ' ι ℚ) (x : ι → ℝ) :
    (fun k => (re (fromRows a b) *ᵥ x) (.inr k)) = re b *ᵥ x := rfl
@[simp] theorem re_zero : re (0 : Matrix κ ι ℚ) = 0 := by ext; simp [re]
theorem re_neg (a : Matrix κ ι ℚ) : re (-a) = -re a := by ext; simp [re]
theorem re_smul (q : ℚ) (a : Matrix κ ι ℚ) : re (q • a) = (q : ℝ) • re a := by ext; simp [re]
theorem re_mul_vec [Fintype ι] [Fintype κ] (s : Matrix κ' κ ℚ) (t : Matrix κ ι ℚ) (x : ι → ℝ) :
    re (s * t) *ᵥ x = re s *ᵥ (re t *ᵥ x) := by rw [re_mul, mulVec_mulVec]
theorem seven_le : (7 : ℝ) ≤ Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith
theorem exp_succ (h : ℝ) : 7 * Real.exp (2 * h) ≤ Real.exp (2 * (h + 1)) := by
  rw [mul_add, Real.exp_add, mul_one, mul_comm]
  exact mul_le_mul_of_nonneg_left seven_le (Real.exp_pos _).le
theorem exp_succ₂ (h : ℝ) : 49 * Real.exp (2 * h) ≤ Real.exp (2 * (h + 2)) := by
  have h₁ := exp_succ h
  have h₂ := exp_succ (h + 1)
  rw [add_assoc, one_add_one_eq_two] at h₂
  linarith
theorem exp_two_add (h h' : ℝ) : Real.exp (2 * (h + h')) = Real.exp (2 * h) * Real.exp (2 * h') := by
  rw [mul_add, Real.exp_add]
theorem one_le_exp₂ {h : ℝ} (h0 : 0 ≤ h) : 1 ≤ Real.exp (2 * h) := Real.one_le_exp (by linarith)
theorem form_sub_comm (Q : Form ι) (x y) : Q (x - y) = Q (y - x) := by
  rw [← neg_sub, QuadraticMap.map_neg]
theorem tri_le_two {Q : Form ι} (h : ∀ x, 0 ≤ Q x) (x y z) : Q (x - z) ≤ 2 * Q (x - y) + 2 * Q (y - z) := by
  simpa using add_le_two h (x - y) (y - z)

variable {M : PP.{0} ℚ} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
theorem map_rows_le {S : M.Sub ι} {T : M.Sub κ} {T' : M.Sub κ'} {a : Matrix κ ι ℚ} {b : Matrix κ' ι ℚ}
    (h : S.map a ≤ T) (h' : S.map b ≤ T') : S.map (fromRows a b) ≤ T.oplus T' := by
  rintro _ ⟨x, hx, rfl⟩
  exact PP.Sub.mem_oplus.2 ⟨h ⟨x, hx, rfl⟩, h' ⟨x, hx, rfl⟩⟩
theorem map_cols_le {S : M.Sub ι} {S' : M.Sub ι'} {T : M.Sub κ} {a : Matrix κ ι ℚ} {b : Matrix κ ι' ℚ}
    (h : S.map a ≤ T) (h' : S'.map b ≤ T) : (S.oplus S').map (fromCols a b) ≤ T := by
  rintro _ ⟨x, hx, rfl⟩
  rw [act_fromCols]
  exact T.1.add_mem (h ⟨_, (PP.Sub.mem_oplus.1 hx).1, rfl⟩) (h' ⟨_, (PP.Sub.mem_oplus.1 hx).2, rfl⟩)
theorem map_one_le [DecidableEq ι] {S S' : M.Sub ι} (h : S ≤ S') : S.map (1 : Matrix ι ι ℚ) ≤ S' := by
  rwa [PP.Sub.map_one]
theorem map_zero_le (S : M.Sub ι) (T : M.Sub κ) : S.map (0 : Matrix κ ι ℚ) ≤ T := by
  rw [PP.Sub.map_zero_matrix]; exact bot_le
theorem map_smul_one_le [DecidableEq ι] (q : ℚ) (S : M.Sub ι) : S.map (q • (1 : Matrix ι ι ℚ)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [act_smul, act_one]
  exact S.1.smul_mem q hx
theorem map_inl_le {S : M.Sub ι} {T : M.Sub κ} {T' : M.Sub κ'} {φ : Matrix (κ ⊕ κ') ι ℚ}
    (h : S.map φ ≤ T.oplus T') : S.map (φ.submatrix Sum.inl id) ≤ T := by
  rintro _ ⟨x, hx, rfl⟩
  exact (PP.Sub.mem_oplus.1 (h ⟨x, hx, rfl⟩)).1

end HeightLimitLattices
