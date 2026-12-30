import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.LinearisationNaturality

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
section
variable {A B n : Type} [CommRing A] [CommRing B] [Fintype n] [DecidableEq n] {J : Ideal A}

theorem commutatorDerivative_add (a b : GL n A) (p q p' q' : Matrix n n A) : commutatorDerivative a b (p + p') (q + q') = commutatorDerivative a b p q + commutatorDerivative a b p' q' := by
  simp only [commutatorDerivative, add_mul, adjoint_apply_add]; abel
theorem commutatorDerivative_smul (a b : GL n A) (c : A) (p q : Matrix n n A) : commutatorDerivative a b (c • p) (c • q) = c • commutatorDerivative a b p q := by
  simp only [commutatorDerivative, Matrix.smul_mul, adjoint_apply_smul, smul_sub, smul_add]
theorem isLinearMap_relationDerivative {g : ℕ} (α β : Fin g → GL n A) : IsLinearMap A (RelationDerivative α β) where
  map_add ξ η := by
    rw [relationDerivative_eq_sum, relationDerivative_eq_sum, relationDerivative_eq_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← adjoint_apply_add, ← commutatorDerivative_add]; rfl
  map_smul c ξ := by
    rw [relationDerivative_eq_sum, relationDerivative_eq_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← adjoint_apply_smul, ← commutatorDerivative_smul]; rfl
theorem trace_relationDerivative {g : ℕ} (α β : Fin g → GL n A) (ξ : Fin g ⊕ Fin g → Matrix n n A) : (RelationDerivative α β ξ).trace = 0 := by
  rw [relationDerivative_eq_sum, trace_sum]
  exact Finset.sum_eq_zero fun i _ => by simp only [trace_adjoint_apply, commutatorDerivative, trace_sub, trace_add]; abel

theorem group_commutator_eq_one_add_lie (hJ : J ^ 3 = ⊥) {a b : GL n A} {x y : Matrix n n A} (hx : entriesMemIdealPow J 1 x) (hy : entriesMemIdealPow J 1 y)
    (ha : a.1 = 1 + x) (hb : b.1 = 1 + y) : (a * b * a⁻¹ * b⁻¹).1 = 1 + (x * y - y * x) := by
  have hab : a.1 * b.1 = b.1 * a.1 + (x * y - y * x) := by rw [ha, hb]; noncomm_ring
  have ia : (a⁻¹).1 - 1 = -((a⁻¹).1 * x) := by
    have := a.inv_mul; rw [ha, mul_add, mul_one] at this; rw [← this]; abel
  have ib : (b⁻¹).1 - 1 = -((b⁻¹).1 * y) := by
    have := b.inv_mul; rw [hb, mul_add, mul_one] at this; rw [← this]; abel
  have p1 : entriesMemIdealPow J 1 ((a⁻¹).1 * (b⁻¹).1 - 1) := by
    rw [show (a⁻¹).1 * (b⁻¹).1 - 1 = ((a⁻¹).1 - 1) * (b⁻¹).1 + ((b⁻¹).1 - 1) by noncomm_ring, ia, ib]
    exact entriesMemIdealPow_add (entriesMemIdealPow_mul_right _ (entriesMemIdealPow_neg (entriesMemIdealPow_mul_left _ hx))) (entriesMemIdealPow_neg (entriesMemIdealPow_mul_left _ hy))
  have k : (x * y - y * x) * ((a⁻¹).1 * (b⁻¹).1 - 1) = 0 := mul_eq_zero_of_entriesMemIdealPow hJ (by norm_num) (entriesMemIdealPow_sub (entriesMemIdealPow_mul hx hy) (entriesMemIdealPow_mul hy hx)) p1
  calc (a * b * a⁻¹ * b⁻¹).1 = (b.1 * a.1 + (x * y - y * x)) * (a⁻¹).1 * (b⁻¹).1 := by simp only [Units.val_mul, hab]
    _ = 1 + (x * y - y * x) + (x * y - y * x) * ((a⁻¹).1 * (b⁻¹).1 - 1) := by
      simp only [add_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_sub, mul_one]; abel
    _ = 1 + (x * y - y * x) := by rw [k, add_zero]
theorem entriesMemIdealPow_symplectic_sum {i j g : ℕ} {Y Z : Fin g ⊕ Fin g → Matrix n n A} (hY : ∀ k, entriesMemIdealPow J i (Y k)) (hZ : ∀ k, entriesMemIdealPow J j (Z k)) : entriesMemIdealPow J (i + j) (mu Y Z) :=
  entriesMemIdealPow_sum _ fun k => entriesMemIdealPow_sub (entriesMemIdealPow_mul (hY _) (hZ _)) (entriesMemIdealPow_mul (hY _) (hZ _))
theorem relation_eq_one_add_symplectic_sum (hJ : J ^ 3 = ⊥) {g : ℕ} (α β : Fin g → GL n A) (h : ∀ i, entriesMemIdealPow J 1 (vl α β i - 1)) :
    (rel α β).1 = 1 + mu (vl α β - 1) (vl α β - 1) := by
  induction g with
  | zero => simp [rel, mu]
  | succ g ih =>
    have e := ih (fun j => α j.succ) (fun j => β j.succ) (fun i => by rw [generator_values_succ]; exact h _)
    have c := group_commutator_eq_one_add_lie (a := α 0) (b := β 0) hJ (h (.inl 0)) (h (.inr 0)) (by simp [vl]) (by simp [vl])
    have m : mu (vl α β - 1) (vl α β - 1) = ((vl α β (.inl 0) - 1) * (vl α β (.inr 0) - 1) - (vl α β (.inr 0) - 1) * (vl α β (.inl 0) - 1)) +
        mu (vl (fun j => α j.succ) (fun j => β j.succ) - 1) (vl (fun j => α j.succ) (fun j => β j.succ) - 1) := by
      rw [mu, mu, Fin.sum_univ_succ]; rfl
    have k := mul_eq_zero_of_entriesMemIdealPow hJ (by norm_num : 3 ≤ (1 + 1) + (1 + 1)) (entriesMemIdealPow_sub (entriesMemIdealPow_mul (h (.inl 0)) (h (.inr 0))) (entriesMemIdealPow_mul (h (.inr 0)) (h (.inl 0))))
      (entriesMemIdealPow_symplectic_sum (Y := vl (fun j => α j.succ) (fun j => β j.succ) - 1) (Z := vl (fun j => α j.succ) (fun j => β j.succ) - 1)
        (fun i => by simp only [Pi.sub_apply, Pi.one_apply]; rw [generator_values_succ]; exact h _) (fun i => by simp only [Pi.sub_apply, Pi.one_apply]; rw [generator_values_succ]; exact h _))
    rw [surface_relation_succ, Units.val_mul, e, show (cm α β 0).1 = _ from c, m, add_mul, one_mul, mul_add, mul_one, k]
    abel
end
end ProPGrothendieck.SurfaceGroupOuterActions.B
