import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.WhittakerFunctions

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningFlatFamilies
open GeneralLinearForms.SymmetricFunctions

variable {K : Type} [Field K] {n : ℕ}

def tv (i j : Fin n) (h : i ≠ j) (c : K) : GL (Fin n) K :=
  ⟨transvection i j c, transvection i j (-c), by rw [transvection_mul_transvection_same _ _ h]; simp,
    by rw [transvection_mul_transvection_same _ _ h]; simp⟩

theorem tv_mul_val_apply (i j : Fin n) (h : i ≠ j) (c : K) (M : GL (Fin n) K) (r s : Fin n) :
    (tv i j h c * M).val r s = if r = i then M.val r s + c * M.val j s else M.val r s := by
  show (transvection i j c * M.val) r s = _
  split_ifs with e
  · subst e; exact transvection_mul_apply_same _ _ _ _ _
  · exact transvection_mul_apply_of_ne _ _ _ _ e _ _

theorem mul_tv_val_apply (i j : Fin n) (h : i ≠ j) (c : K) (M : GL (Fin n) K) (r s : Fin n) :
    (M * tv i j h c).val r s = if s = j then M.val r s + c * M.val r i else M.val r s := by
  show (M.val * transvection i j c) r s = _
  split_ifs with e
  · subst e; exact mul_transvection_apply_same _ _ _ _ _
  · exact mul_transvection_apply_of_ne _ _ _ _ e _ _

theorem transvection_val_apply₃ (i j : Fin n) (h : i ≠ j) (c : K) (r s : Fin n) : (tv i j h c).val r s = if r = s then 1 else if r = i ∧ s = j then c else 0 := by
  have := mul_tv_val_apply i j h c 1 r s
  rw [one_mul] at this
  rw [this]
  simp only [Units.val_one, Matrix.one_apply]
  by_cases e1 : s = j <;> by_cases e2 : r = s <;> by_cases e3 : r = i <;> simp_all

theorem transvection_inv_eq_neg (i j : Fin n) (h : i ≠ j) (c : K) : (tv i j h c)⁻¹ = tv i j h (-c) := by
  apply Units.ext; rfl

def BlockWeylElement (a b : Fin n) (h : a ≠ b) : GL (Fin n) K := tv a b h 1 * tv b a h.symm (-1) * tv a b h 1

theorem Wt_r (a b : Fin n) (h : a ≠ b) (N : GL (Fin n) K) (r s : Fin n) :
    (N * BlockWeylElement a b h).val r s = if s = a then -N.val r b else if s = b then N.val r a else N.val r s := by
  unfold BlockWeylElement
  rw [← mul_assoc, ← mul_assoc]
  simp only [mul_tv_val_apply]
  by_cases e1 : s = a
  · subst e1; simp [h, h.symm]
  · by_cases e2 : s = b
    · subst e2; simp [h, h.symm]
    · simp [e1, e2]

def IsUpperTriangularWithDiag₂ (B : GL (Fin n) K) (τ : Fin n → Kˣ) : Prop := ∀ i j, j ≤ i → B.val i j = if i = j then (τ i).val else 0

theorem isUpperTriangularWithDiag_unipotent_mul_diagonal {y : GL (Fin n) K} (hy : Uni y) (τ : Fin n → Kˣ) : IsUpperTriangularWithDiag₂ (y * dg τ) τ := fun i j hj => by
  show (y.val * diagonal fun i => (τ i).val) i j = _
  rw [Matrix.mul_diagonal, hy i j hj]
  split_ifs with e
  · rw [e, one_mul]
  · rw [zero_mul]

theorem exists_unipotent_of_isUpperTriangularWithDiag {B : GL (Fin n) K} {τ : Fin n → Kˣ} (h : IsUpperTriangularWithDiag₂ B τ) : ∃ y, Uni y ∧ B = y * dg τ := by
  refine ⟨B * (dg τ)⁻¹, fun i j hj => ?_, by rw [inv_mul_cancel_right]⟩
  show (B.val * diagonal fun i => ((τ i)⁻¹ : Kˣ).val) i j = _
  rw [Matrix.mul_diagonal, h i j hj]
  split_ifs with e
  · rw [e]; simp
  · rw [zero_mul]

theorem exists_isUpperTriangularWithDiag {B : GL (Fin n) K} (h : ∀ i j, j < i → B.val i j = 0) : ∃ τ, IsUpperTriangularWithDiag₂ B τ := by
  have hd : B.val.det = ∏ i, B.val i i := Matrix.det_of_isUpperTriangular fun i j hij => h i j hij
  have hu : B.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 B.isUnit).ne_zero
  rw [hd, Finset.prod_ne_zero_iff] at hu
  refine ⟨fun i => Units.mk0 _ (hu i (Finset.mem_univ i)), fun i j hj => ?_⟩
  split_ifs with e
  · rw [e]; rfl
  · exact h i j (lt_of_le_of_ne hj (Ne.symm e))

theorem case1 (a b : Fin n) (hab : a.val + 1 = b.val) (h : b ≠ a) (B : GL (Fin n) K) (h0 : ∀ i j, j < i → B.val i j = 0) (z c : K)
    (hc : c * (B.val b b + z * B.val a b) = z * B.val a a) :
    (∀ i j, j < i → (tv b a h z * B * tv b a h (-c)).val i j = 0) ∧ (∀ i, i ≠ a → i ≠ b → (tv b a h z * B * tv b a h (-c)).val i i = B.val i i) ∧
      (tv b a h z * B * tv b a h (-c)).val a a * (tv b a h z * B * tv b a h (-c)).val b b = B.val a a * B.val b b := by
  have hba : B.val b a = 0 := h0 b a (Fin.lt_def.2 (by omega))
  refine ⟨fun i j hj => ?_, fun i h1 h2 => ?_, ?_⟩
  · have hj' := Fin.lt_def.1 hj
    simp only [mul_tv_val_apply, tv_mul_val_apply]
    by_cases e1 : j = a
    · subst e1
      by_cases e2 : i = b
      · subst e2; simp only [if_true]; rw [hba]; linear_combination -hc
      · have e2' := Fin.val_ne_of_ne e2
        simp only [if_true, if_neg e2]
        rw [h0 i j hj, h0 i b (Fin.lt_def.2 (by omega))]; ring
    · have e1' := Fin.val_ne_of_ne e1
      simp only [if_neg e1]
      by_cases e2 : i = b
      · subst e2; simp only [if_true]
        rw [h0 i j hj, h0 a j (Fin.lt_def.2 (by omega))]; ring
      · simp only [if_neg e2]; exact h0 i j hj
  · simp only [mul_tv_val_apply, tv_mul_val_apply, if_neg h1, if_neg h2]
  · simp only [mul_tv_val_apply, tv_mul_val_apply, if_true, if_neg h, if_neg h.symm]
    linear_combination (-B.val a b) * hc

theorem case2 (a b : Fin n) (hab : a.val + 1 = b.val) (h : b ≠ a) (B : GL (Fin n) K) (h0 : ∀ i j, j < i → B.val i j = 0) (z c : K)
    (hc : c * (z * B.val a a) = B.val b b + z * B.val a b) :
    (∀ i j, j < i → (tv b a h z * B * tv a b h.symm (-c) * BlockWeylElement a b h.symm).val i j = 0) ∧
      (∀ i, i ≠ a → i ≠ b → (tv b a h z * B * tv a b h.symm (-c) * BlockWeylElement a b h.symm).val i i = B.val i i) ∧
      (tv b a h z * B * tv a b h.symm (-c) * BlockWeylElement a b h.symm).val a a * (tv b a h z * B * tv a b h.symm (-c) * BlockWeylElement a b h.symm).val b b = B.val a a * B.val b b := by
  have hba : B.val b a = 0 := h0 b a (Fin.lt_def.2 (by omega))
  refine ⟨fun i j hj => ?_, fun i h1 h2 => ?_, ?_⟩
  · have hj' := Fin.lt_def.1 hj
    simp only [Wt_r, mul_tv_val_apply, tv_mul_val_apply]
    by_cases e1 : j = a
    · subst e1
      by_cases e2 : i = b
      · subst e2; simp only [if_true]; rw [hba]; linear_combination hc
      · have e2' := Fin.val_ne_of_ne e2
        simp only [if_true, if_neg e2]
        rw [h0 i j hj, h0 i b (Fin.lt_def.2 (by omega))]; ring
    · have e1' := Fin.val_ne_of_ne e1
      simp only [if_neg e1]
      by_cases e3 : j = b
      · subst e3
        have e2 : i ≠ j := fun e => by rw [e] at hj'; omega
        simp only [if_true, if_neg h.symm, if_neg e2]
        exact h0 i a (Fin.lt_def.2 (by omega))
      · simp only [if_neg e3]
        by_cases e2 : i = b
        · subst e2; simp only [if_true]
          rw [h0 i j hj, h0 a j (Fin.lt_def.2 (by omega))]; ring
        · simp only [if_neg e2]; exact h0 i j hj
  · simp only [Wt_r, mul_tv_val_apply, tv_mul_val_apply, if_neg h1, if_neg h2]
  · simp only [Wt_r, mul_tv_val_apply, tv_mul_val_apply, if_true, if_neg h, if_neg h.symm]
    rw [hba]
    linear_combination (B.val a a) * hc

end GeneralLinearForms.Proofs₂.IntertwiningFlatFamilies
