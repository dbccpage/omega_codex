import Gln.AutomorphicForms.GeneralLinear.SpinorGroup.Statement

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorRows
open GeneralLinearForms.SpinorDefinitions

variable {R : Type} [CommRing R] {n : ℕ}

theorem fM_mul_ix_row_of_notMem (i : Fin n) (J : Finset (Fin n)) (hi : i ∉ J) (X : SpinorMatrix R n) (c : Fin (2 ^ n)) :
    (fM R i * X) (ix n J) c = (-1) ^ (J.filter (i < ·)).card * X (ix n (insert i J)) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (ix n (insert i J))]
  · simp [fM, hi]
  · intro B _ hB
    simp only [fM, of_apply, Equiv.symm_apply_apply]
    rw [if_neg]
    · simp
    rintro ⟨_, h⟩
    apply hB
    rw [← h, Equiv.apply_symm_apply]
  · simp

theorem fM_mul_ix_row_eq_zero_of_mem (i : Fin n) (J : Finset (Fin n)) (hi : i ∈ J) (X : SpinorMatrix R n) (c : Fin (2 ^ n)) :
    (fM R i * X) (ix n J) c = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro B _
  simp [fM, hi]

theorem uniq (γ : Fin n → SpinorMatrix R n) (A B : SpinorMatrix R n) (h0 : A (oo n) = B (oo n))
    (hA : ∀ i, fM R i * A = A * γ i) (hB : ∀ i, fM R i * B = B * γ i) : A = B := by
  have key : ∀ I : Finset (Fin n), A (ix n I) = B (ix n I) := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact h0
    | @insert i J hi ih =>
      funext c
      have e1 := congrFun (congrFun (hA i) (ix n J)) c
      have e2 := congrFun (congrFun (hB i) (ix n J)) c
      rw [fM_mul_ix_row_of_notMem i J hi, Matrix.mul_apply] at e1 e2
      rw [ih] at e1
      have hs : ((-1 : R) ^ (J.filter (i < ·)).card) * (-1) ^ (J.filter (i < ·)).card = 1 := by
        rw [← mul_pow]; simp
      calc A (ix n (insert i J)) c
          = ((-1 : R) ^ (J.filter (i < ·)).card * (-1) ^ (J.filter (i < ·)).card) * A (ix n (insert i J)) c := by
            rw [hs, one_mul]
        _ = _ := by rw [mul_assoc, e1, ← e2, ← mul_assoc, hs, one_mul]
  ext x c
  have := congrFun (key ((ix n).symm x)) c
  simpa using this

theorem anti (γ : Fin n → SpinorMatrix R n) (hγ : ∀ i j, γ i * γ j + γ j * γ i = 0 ∧ γ i * γ i = 0) (i j : Fin n) :
    γ j * γ i = -(γ i * γ j) := by
  rw [eq_neg_iff_add_eq_zero, add_comm]; exact (hγ i j).1

theorem list_comm (x : SpinorMatrix R n) (l : List (SpinorMatrix R n)) (h : ∀ y ∈ l, y * x = -(x * y)) :
    l.prod * x = (-1 : R) ^ l.length • (x * l.prod) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a * x = -(x * a) := h a (by simp)
    have iht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    calc (a :: t).prod * x = a * (t.prod * x) := by rw [List.prod_cons, mul_assoc]
      _ = (-1 : R) ^ t.length • ((a * x) * t.prod) := by rw [iht, mul_smul_comm, mul_assoc]
      _ = _ := by
        rw [ha, List.prod_cons, List.length_cons, pow_succ, mul_neg_one, neg_smul, neg_mul, smul_neg, mul_assoc]

theorem orderedProduct_mul_eq_sign_smul_mul (γ : Fin n → SpinorMatrix R n) (hγ : ∀ i j, γ i * γ j + γ j * γ i = 0 ∧ γ i * γ i = 0)
    (i : Fin n) (s : Finset (Fin n)) : pr γ s * γ i = (-1 : R) ^ s.card • (γ i * pr γ s) := by
  unfold pr
  rw [list_comm, List.length_map, Finset.length_sort]
  intro y hy
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
  exact anti γ hγ i j

theorem pr_insert_of_forall_lt (γ : Fin n → SpinorMatrix R n) (a : Fin n) (s : Finset (Fin n)) (h : ∀ b ∈ s, a < b) :
    pr γ (insert a s) = γ a * pr γ s := by
  have ha : a ∉ s := fun h' => lt_irrefl a (h a h')
  unfold pr
  rw [Finset.sort_insert _ (fun b hb => (h b hb).le) ha, List.map_cons, List.prod_cons]
