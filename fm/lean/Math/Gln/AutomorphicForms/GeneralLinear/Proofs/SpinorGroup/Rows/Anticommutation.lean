import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Rows.OrderedProducts

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorRows
open GeneralLinearForms.SpinorDefinitions

variable {R : Type} [CommRing R] {n : ℕ}

theorem orderedProduct_mul_eq_ite_insert (γ : Fin n → SpinorMatrix R n) (hγ : ∀ i j, γ i * γ j + γ j * γ i = 0 ∧ γ i * γ i = 0)
    (i : Fin n) (J : Finset (Fin n)) :
    pr γ J * γ i = if i ∈ J then 0 else (-1 : R) ^ (J.filter (i < ·)).card • pr γ (insert i J) := by
  induction J using Finset.induction_on_min with
  | empty => simp [pr]
  | insert m s hm ih =>
    rw [pr_insert_of_forall_lt γ m s hm, mul_assoc]
    by_cases him : i = m
    · subst him
      rw [orderedProduct_mul_eq_sign_smul_mul γ hγ, mul_smul_comm, ← mul_assoc, (hγ i i).2, zero_mul, smul_zero,
        if_pos (Finset.mem_insert_self _ _)]
    by_cases his : i ∈ s
    · rw [ih, if_pos his, mul_zero, if_pos (Finset.mem_insert_of_mem his)]
    have hiJ : i ∉ insert m s := by simp [him, his]
    rw [if_neg hiJ]
    rcases lt_or_gt_of_ne him with hlt | hgt
    · have hall : ∀ b ∈ insert m s, i < b := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hlt
        · exact hlt.trans (hm b hb)
      rw [← mul_assoc, ← pr_insert_of_forall_lt γ m s hm, orderedProduct_mul_eq_sign_smul_mul γ hγ, Finset.filter_true_of_mem hall, pr_insert_of_forall_lt γ i _ hall]
    · have hall : ∀ b ∈ insert i s, m < b := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hgt
        · exact hm b hb
      rw [ih, if_neg his, mul_smul_comm, ← pr_insert_of_forall_lt γ m (insert i s) hall, Finset.insert_comm,
        Finset.filter_insert, if_neg (lt_asymm hgt)]

theorem row_eq (γ : Fin n → SpinorMatrix R n) (hγ : ∀ i j, γ i * γ j + γ j * γ i = 0 ∧ γ i * γ i = 0) (i : Fin n) :
    fM R i * cliffordProductRowMatrix γ = cliffordProductRowMatrix γ * γ i := by
  ext A c
  obtain ⟨J, rfl⟩ := (ix n).surjective A
  have r : (cliffordProductRowMatrix γ * γ i) (ix n J) c = (pr γ J * γ i) (oo n) c := by
    simp only [Matrix.mul_apply, cliffordProductRowMatrix, of_apply, Equiv.symm_apply_apply]
  rw [r, orderedProduct_mul_eq_ite_insert γ hγ]
  by_cases hi : i ∈ J
  · rw [fM_mul_ix_row_eq_zero_of_mem i J hi, if_pos hi]; simp
  · rw [fM_mul_ix_row_of_notMem i J hi, if_neg hi]; simp [cliffordProductRowMatrix]

theorem rowMatrix_row_empty (γ : Fin n → SpinorMatrix R n) : cliffordProductRowMatrix γ (oo n) = Pi.single (oo n) 1 := by
  funext c
  simp only [cliffordProductRowMatrix, of_apply, oo, Equiv.symm_apply_apply]
  simp only [pr, Finset.sort_empty, List.map_nil, List.prod_nil]
  rw [Matrix.one_apply, Pi.single_apply]
  by_cases hc : c = ix n ∅
  · simp [hc]
  · simp [hc, Ne.symm hc]

theorem sum_sq (c : Fin n → SpinorMatrix R n) (hc : ∀ i j, c i * c j + c j * c i = 0) (hc2 : ∀ i, c i * c i = 0)
    (s : Finset (Fin n)) : (∑ i ∈ s, c i) * (∑ i ∈ s, c i) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_mul, mul_add, mul_add, hc2, ih, zero_add, add_zero, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => hc a j

theorem lc_sq (γ : Fin n → SpinorMatrix R n) (hγ : ∀ i j, γ i * γ j + γ j * γ i = 0 ∧ γ i * γ i = 0)
    (x : Fin n → R) : lc γ x * lc γ x = 0 := by
  unfold lc
  refine sum_sq (fun i => x i • γ i) (fun i j => ?_) (fun i => ?_) _
  · simp only [smul_mul_smul_comm, mul_comm (x j) (x i), ← smul_add, (hγ i j).1, smul_zero]
  · simp only [smul_mul_smul_comm, (hγ i i).2, smul_zero]

def L (γ : Fin n → SpinorMatrix R n) : (Fin n → R) →ₗ[R] SpinorMatrix R n where
  toFun := lc γ
  map_add' x y := by simp only [lc, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp only [lc, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

theorem lc_anti (γ : Fin n → SpinorMatrix R n) (hγ : ∀ i j, γ i * γ j + γ j * γ i = 0 ∧ γ i * γ i = 0)
    (x y : Fin n → R) : lc γ x * lc γ y + lc γ y * lc γ x = 0 := by
  have h := lc_sq γ hγ (x + y)
  have hl : lc γ (x + y) = lc γ x + lc γ y := (L γ).map_add x y
  rw [hl, add_mul, mul_add, mul_add, lc_sq γ hγ x, lc_sq γ hγ y, zero_add, add_zero] at h
  exact h
