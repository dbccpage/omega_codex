import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Statement
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.SenOperatorRankOne.Arch

noncomputable section

variable (p : ℕ) [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

omit [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] in
theorem traceGram_eq_transpose_mul_mul {n : ℕ} (e e' : Fin n → Cb) (P : Fin n → Fin n → Cb)
    (Q : Finset (baseGaloisGroup p)) (hP : ∀ q ∈ Q, ∀ i j, q • P i j = P i j)
    (he' : ∀ i, e' i = ∑ a, e a * P a i) :
    (Matrix.of fun i j => ∑ q ∈ Q, q • (e' i * e' j)) =
      (Matrix.of P).transpose * (Matrix.of fun i j => ∑ q ∈ Q, q • (e i * e j)) *
        Matrix.of P := by
  ext i j
  have h1 : ∀ q ∈ Q, q • (e' i * e' j) = ∑ a, ∑ b, P a i * q • (e a * e b) * P b j := by
    intro q hq
    rw [he' i, he' j, Finset.sum_mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show e a * P a i * (e b * P b j) = (e a * e b) * (P a i * P b j) by ring,
      smul_mul' q (e a * e b) (P a i * P b j), smul_mul' q (P a i) (P b j), hP q hq, hP q hq]
    ring
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_congr rfl h1]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]

omit [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb] in
theorem norm_prod_sub_prod_lt_one {ι : Type} (s : Finset ι) (a b : ι → Cb) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hb : ∀ i, ‖b i‖ ≤ 1) (hab : ∀ i, ‖a i - b i‖ < 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (ha j)) ih
    · rw [norm_mul]
      have hpb : ‖∏ i ∈ s, b i‖ ≤ 1 := by
        rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hb i)
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hpb) (hab j)

omit [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb] in
theorem norm_finset_sum_lt_one_tilt {ι : Type} (s : Finset ι) (f : ι → Cb) (hf : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (hf j (Finset.mem_insert_self _ _))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

omit [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb] in
theorem norm_det_eq_one_of_norm_sub_one_lt_one {n : ℕ} (P : Fin n → Fin n → Cb)
    (hP1 : ∀ i j, ‖P i j - (if i = j then 1 else 0)‖ < 1) : ‖(Matrix.of P).det‖ = 1 := by
  have hle : ∀ i j, ‖(Matrix.of P) i j‖ ≤ 1 := by
    intro i j
    have h := IsUltrametricDist.norm_add_le_max (P i j - (if i = j then 1 else 0))
      (if i = j then (1 : Cb) else 0)
    rw [sub_add_cancel] at h
    refine h.trans (max_le (hP1 i j).le ?_)
    split_ifs <;> simp
  have hle1 : ∀ i j, ‖(1 : Matrix (Fin n) (Fin n) Cb) i j‖ ≤ 1 := by
    intro i j; rw [Matrix.one_apply]; split_ifs <;> simp
  have hsub : ∀ i j, ‖(Matrix.of P) i j - (1 : Matrix (Fin n) (Fin n) Cb) i j‖ < 1 := by
    intro i j; rw [Matrix.one_apply, Matrix.of_apply]; exact hP1 i j
  have hd : ‖(Matrix.of P).det - 1‖ < 1 := by
    have e : (Matrix.of P).det - 1 = (Matrix.of P).det - (1 : Matrix (Fin n) (Fin n) Cb).det := by
      rw [Matrix.det_one]
    rw [e, Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
    refine norm_finset_sum_lt_one_tilt _ _ fun σ _ => ?_
    rw [← smul_sub]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul]
      exact norm_prod_sub_prod_lt_one _ _ _ (fun i => hle _ _) (fun i => hle1 _ _) (fun i => hsub _ _)
    · rw [h, Units.neg_smul, one_smul, norm_neg]
      exact norm_prod_sub_prod_lt_one _ _ _ (fun i => hle _ _) (fun i => hle1 _ _) (fun i => hsub _ _)
  have e2 : (Matrix.of P).det = 1 + ((Matrix.of P).det - 1) := by ring
  rw [e2, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hd.ne'),
    norm_one]
  exact max_eq_left hd.le

omit [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] in
theorem norm_det_traceGram_eq_of_basis_change {n : ℕ} (e e' : Fin n → Cb) (P : Fin n → Fin n → Cb)
    (Q : Finset (baseGaloisGroup p)) (hP : ∀ q ∈ Q, ∀ i j, q • P i j = P i j)
    (hP1 : ∀ i j, ‖P i j - (if i = j then 1 else 0)‖ < 1)
    (he' : ∀ i, e' i = ∑ a, e a * P a i) :
    ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (e' i * e' j)).det‖ =
      ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (e i * e j)).det‖ := by
  rw [traceGram_eq_transpose_mul_mul p e e' P Q hP he', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    norm_mul, norm_mul, norm_det_eq_one_of_norm_sub_one_lt_one P hP1, one_mul, mul_one]

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
