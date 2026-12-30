import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas

namespace ArtinSoluble.C.Hadamard
open Finset

variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem norm_det_le (A : Matrix ι ι K) (B : ι → ℝ) (h : ∀ i j, ‖A i j‖ ≤ B i) :
    ‖A.det‖ ≤ ∏ i, B i := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (prod_nonneg fun i _ => (norm_nonneg _).trans (h i i)) fun σ _ => ?_
  rw [norm_units_zsmul, norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _

omit [Fintype ι] in
theorem norm_prod_sub_le (s : Finset ι) (a b : ι → K) {M d : ℝ} (hM : 1 ≤ M) (hd : 0 ≤ d)
    (ha : ∀ i, ‖a i‖ ≤ M) (hb : ∀ i, ‖b i‖ ≤ M) (h : ∀ i, ‖a i - b i‖ ≤ d) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ d * M ^ s.card := by
  have h0 : 0 ≤ M := by linarith
  induction s using Finset.induction_on with
  | empty => simpa
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, card_insert_of_notMem hj,
      show a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (∏ i ∈ s, a i - ∏ i ∈ s, b i) * a j + (a j - b j) * ∏ i ∈ s, b i by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, pow_succ, ← mul_assoc]; gcongr; exact ha j
    · rw [norm_mul, norm_prod]
      refine mul_le_mul (h j) ?_ (by positivity) hd
      refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hb i).trans ?_
      rw [prod_const]; exact pow_le_pow_right₀ hM (by omega)

theorem norm_det_sub_le (A B : Matrix ι ι K) {M d : ℝ} (hM : 1 ≤ M) (hd : 0 ≤ d)
    (ha : ∀ i j, ‖A i j‖ ≤ M) (hb : ∀ i j, ‖B i j‖ ≤ M) (h : ∀ i j, ‖A i j - B i j‖ ≤ d) :
    ‖A.det - B.det‖ ≤ d * M ^ Fintype.card ι := by
  rw [Matrix.det_apply, Matrix.det_apply, ← sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun σ _ => ?_
  rw [← smul_sub, norm_units_zsmul]
  exact norm_prod_sub_le _ _ _ hM hd (fun _ => ha _ _) (fun _ => hb _ _) fun _ => h _ _

theorem exists_minor_fin (m : ℕ) {M : ℝ} (hM : 0 ≤ M) : ∀ (k : ℕ) (A : Matrix (Fin (m + k)) (Fin (m + k)) K),
    (∀ i j, ‖A i j‖ ≤ M) →
    ∃ c : Fin m → Fin (m + k), ‖A.det‖ ≤ M ^ k * ‖(A.submatrix (Fin.castAdd k) c).det‖
  | 0, A, _ => ⟨id, by rw [pow_zero, one_mul]; exact le_rfl⟩
  | k + 1, A, h => by
    have e := Matrix.det_succ_row (n := m + k) A (Fin.last _)
    obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (univ_nonempty (α := Fin (m + k + 1)))
      (fun j => (-1) ^ ((Fin.last (m + k) : ℕ) + j) * A (Fin.last _) j *
        (A.submatrix (Fin.last (m + k)).succAbove j.succAbove).det)
    obtain ⟨c, hc⟩ := exists_minor_fin m hM k (A.submatrix Fin.castSucc j.succAbove) fun _ _ => h _ _
    refine ⟨j.succAbove ∘ c, ((congrArg norm e).le.trans hj).trans ?_⟩
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Fin.succAbove_last]
    rw [pow_succ', mul_assoc]
    exact mul_le_mul (h _ _) hc (norm_nonneg _) hM

theorem exists_minor (A : Matrix ι ι K) (I : Finset ι) {M : ℝ} (hM : 1 ≤ M) (h : ∀ i j, ‖A i j‖ ≤ M) :
    ∃ c : I → ι, ‖A.det‖ ≤ M ^ Fintype.card ι * ‖(A.submatrix Subtype.val c).det‖ := by
  let e₁ := (Fintype.equivFin I).symm
  let e₂ := (Fintype.equivFin {i // i ∉ I}).symm
  let e := finSumFinEquiv.symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ I)))
  obtain ⟨c, hc⟩ := exists_minor_fin _ (zero_le_one.trans hM) _ (A.submatrix e e) fun _ _ => h _ _
  refine ⟨e ∘ c ∘ e₁.symm, ?_⟩
  rw [Matrix.det_submatrix_equiv_self] at hc
  refine hc.trans (mul_le_mul (pow_le_pow_right₀ hM (Fintype.card_subtype_le _)) (le_of_eq ?_)
    (norm_nonneg _) (by positivity))
  rw [← Matrix.det_submatrix_equiv_self e₁]
  congr 2
  ext i j
  simp [e]

end ArtinSoluble.C.Hadamard
