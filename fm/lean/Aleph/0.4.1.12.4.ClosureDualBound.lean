/-!
# Closure repair and weak duality on a supplied carrier

Source: `atlas/papers/003_projection_obstruction/040_so_k_invariant_gauge_classification`,
Theorems 4.2 and 6.1, files `gs002_l003_05_mixed_closure_bound` and
`gs002_l003_06_mixed_duality_weak`. The paper uses real values and the density
step `le_of_forall_gt_imp_ge_of_dense` for cofinal repairs. This module keeps
the steps that do not use that density fact.

A supplied additive differential with `d1 ∘ d0 = 0` leaves `d1` unchanged
when an exact repair is added. A witness that vanishes on the image of `d0`
is unchanged when that repair is subtracted. If some repair attains the
primal value, a lower bound on every repair is a lower bound on that value.

AuthorityEffect: None.

Terms: the carriers, the addition, the differentials, and the cost are supplied.
-/

namespace Aleph.ClosureDualBound

theorem closure_repair_invariant_add
    {C0 C1 C2 : Type}
    (add1 : C1 → C1 → C1)
    (add2 : C2 → C2 → C2)
    (zero2 : C2)
    (d0 : C0 → C1)
    (d1 : C1 → C2)
    (d1_add : ∀ x y, d1 (add1 x y) = add2 (d1 x) (d1 y))
    (add2_zero : ∀ z, add2 z zero2 = z)
    (hcomp : ∀ a, d1 (d0 a) = zero2)
    (h : C1) (a : C0) :
    d1 (add1 h (d0 a)) = d1 h := by
  rw [d1_add, hcomp, add2_zero]

theorem closure_repair_invariant_sub
    {C0 C1 C2 : Type}
    (add1 : C1 → C1 → C1)
    (neg1 : C1 → C1)
    (sub1 : C1 → C1 → C1)
    (add2 : C2 → C2 → C2)
    (neg2 : C2 → C2)
    (zero2 : C2)
    (d0 : C0 → C1)
    (d1 : C1 → C2)
    (d1_add : ∀ x y, d1 (add1 x y) = add2 (d1 x) (d1 y))
    (d1_neg : ∀ x, d1 (neg1 x) = neg2 (d1 x))
    (sub1_def : ∀ x y, sub1 x y = add1 x (neg1 y))
    (neg2_zero : neg2 zero2 = zero2)
    (add2_zero : ∀ z, add2 z zero2 = z)
    (hcomp : ∀ a, d1 (d0 a) = zero2)
    (h : C1) (a : C0) :
    d1 (sub1 h (d0 a)) = d1 h := by
  rw [sub1_def, d1_add, d1_neg, hcomp, neg2_zero, add2_zero]

theorem closure_bound_from_minimizer
    {A : Type} (K gamma phi : Int) (cost : A → Int)
    (hmin : ∃ a, cost a = phi)
    (hbound : ∀ a, gamma ≤ K * cost a) :
    gamma ≤ K * phi := by
  rcases hmin with ⟨a, ha⟩
  rw [← ha]
  exact hbound a

theorem dual_witness_repair_invariant_sub
    {C0 C1 : Type}
    (add1 : C1 → C1 → C1)
    (neg1 : C1 → C1)
    (sub1 : C1 → C1 → C1)
    (d0 : C0 → C1)
    (witness : C1 → Int)
    (w_add : ∀ x y, witness (add1 x y) = witness x + witness y)
    (w_neg : ∀ x, witness (neg1 x) = - witness x)
    (sub1_def : ∀ x y, sub1 x y = add1 x (neg1 y))
    (hdiv : ∀ a, witness (d0 a) = 0)
    (ω : C1) (a : C0) :
    witness (sub1 ω (d0 a)) = witness ω := by
  rw [sub1_def, w_add, w_neg, hdiv, Int.neg_zero, Int.add_zero]

theorem dual_witness_bound_from_minimizer
    {A : Type} (value primal : Int) (cost : A → Int)
    (hmin : ∃ a, cost a = primal)
    (hbound : ∀ a, value ≤ cost a) :
    value ≤ primal := by
  rcases hmin with ⟨a, ha⟩
  rw [← ha]
  exact hbound a

#print axioms closure_repair_invariant_add
#print axioms closure_repair_invariant_sub
#print axioms closure_bound_from_minimizer
#print axioms dual_witness_repair_invariant_sub
#print axioms dual_witness_bound_from_minimizer

end Aleph.ClosureDualBound
