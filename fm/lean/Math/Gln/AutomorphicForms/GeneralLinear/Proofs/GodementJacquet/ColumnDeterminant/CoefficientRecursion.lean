import Mathlib

open Polynomial

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ColumnDeterminantCoefficients

variable {R : Type} [Ring R]

def fP (p : Prop) [Decidable p] (x : R) : R[X] := C x + if p then X else 0
def fQ (p : Prop) [Decidable p] (x : R) : R[X] := (if p then 1 else 0) + C x * X

theorem deg_fP (p : Prop) [Decidable p] (x : R) : (fP p x).natDegree ≤ 1 := by
  unfold fP
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  split_ifs
  · exact natDegree_X_le
  · simp

theorem refl_fP (p : Prop) [Decidable p] (x : R) : reflect 1 (fP p x) = fQ p x := by
  have hX : reflect 1 (X : R[X]) = 1 := by
    have := reflect_monomial (R := R) 1 1
    rwa [pow_one, revAt_le le_rfl, Nat.sub_self, pow_zero] at this
  unfold fP fQ
  rw [reflect_add, reflect_C, pow_one, add_comm]
  split_ifs
  · rw [hX]
  · simp

variable {ι : Type} (p : ι → Prop) [DecidablePred p] (x : ι → R)

theorem list_refl (l : List ι) : ((l.map fun b => fP (p b) (x b)).prod).natDegree ≤ l.length ∧
    reflect l.length ((l.map fun b => fP (p b) (x b)).prod) = (l.map fun b => fQ (p b) (x b)).prod := by
  induction l with
  | nil => simp
  | cons h t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [add_comm t.length 1]
    exact ⟨natDegree_mul_le.trans (add_le_add (deg_fP _ _) ih.1), by rw [reflect_mul _ _ (deg_fP _ _) ih.1, refl_fP, ih.2]⟩

theorem list_eval (l : List ι) (c : R) (hc : ∀ a, Commute a c) :
    eval₂ (RingHom.id R) c ((l.map fun b => fP (p b) (x b)).prod) = (l.map fun b => x b + if p b then c else 0).prod := by
  change eval₂RingHom' (RingHom.id R) c hc _ = _
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  change eval₂ (RingHom.id R) c (fP (p b) (x b)) = _
  unfold fP
  rw [eval₂_add, eval₂_C]
  split_ifs <;> simp

theorem hom (l : List ι) (c : R) (hc : ∀ a, Commute a c) : (l.map fun b => x b + if p b then c else 0).prod =
    ∑ i ∈ Finset.range (l.length + 1), ((l.map fun b => fQ (p b) (x b)).prod).coeff i * c ^ (l.length - i) := by
  obtain ⟨h1, h2⟩ := list_refl p x l
  rw [← list_eval p x l c hc, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le h1), ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ l.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← h2, coeff_reflect, revAt_le hi', Nat.succ_sub_one]
  rfl

theorem coeff_factor_mul_zero (q : Prop) [Decidable q] (y : R) (Q : R[X]) : (fQ q y * Q).coeff 0 = if q then Q.coeff 0 else 0 := by
  unfold fQ
  rw [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero]
  split_ifs <;> simp

theorem coeff_factor_mul_succ (q : Prop) [Decidable q] (y : R) (Q : R[X]) (k : ℕ) :
    (fQ q y * Q).coeff (k + 1) = (if q then Q.coeff (k + 1) else 0) + y * Q.coeff k := by
  unfold fQ
  rw [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]
  split_ifs <;> simp

end GeneralLinearForms.GodementJacquet.ColumnDeterminantCoefficients
