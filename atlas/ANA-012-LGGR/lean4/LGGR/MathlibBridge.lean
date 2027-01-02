module

public import LGGR.Report
public import LGGR.EvaluatedPathKernels
public import LGGR.GramProbes
public import LGGR.DescentAndTransport
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.GroupWithZero.Action.Pi
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Identifications with Mathlib objects. The finite sums retain multiplicity. -/

namespace LGGR

theorem reportKernel_eq_ker {X R : Type*} (p : X → R) :
    reportKernel p = Setoid.ker p := rfl

theorem joint_kernel {X A B : Type*} (p : X → A) (q : X → B) :
    Setoid.ker (fun x => (p x, q x)) = Setoid.ker p ⊓ Setoid.ker q := by
  ext x y
  change (p x, q x) = (p y, q y) ↔ _
  exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩

/-- The Mathlib-free boundary bijection supplies all fields of an equivalence. -/
def boundaryEquiv {X Y : Type*} (e : PaperAE004.BoundaryBijection X Y) : X ≃ Y :=
  ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩

theorem vsum_eq_sum {n : Nat} (f : Fin n → ℚ) : LGGRVI.vsum f = ∑ i, f i := by
  induction n with
  | zero => simp [LGGRVI.vsum]
  | succ n ih => rw [LGGRVI.vsum_succ, Fin.sum_univ_castSucc, ih, add_comm]

theorem mulVec_eq_mathlib {r c : Nat} (M : Matrix (Fin r) (Fin c) ℚ) (x : Fin c → ℚ) :
    LGGRVI.mulVec M x = M.mulVec x := by
  funext i
  exact vsum_eq_sum _

theorem gram_eq_transpose_mul {r c : Nat} (M : Matrix (Fin r) (Fin c) ℚ) :
    LGGRVI.gram M = M.transpose * M := by
  funext i j
  exact vsum_eq_sum _

theorem gram_kernel {r c : Nat} (M : Matrix (Fin r) (Fin c) ℚ) (x : Fin c → ℚ) :
    (M.transpose * M).mulVec x = 0 ↔ M.mulVec x = 0 := by
  have left : LGGRVI.applyGram M x = (M.transpose * M).mulVec x := by
    calc
      LGGRVI.applyGram M x = (Matrix.mulVec (LGGRVI.gram M) x) := mulVec_eq_mathlib _ _
      _ = _ := congrArg (fun N : Matrix (Fin c) (Fin c) ℚ => N.mulVec x) (gram_eq_transpose_mul M)
  have h := LGGRVI.gram_kernel_iff M x
  rw [left, mulVec_eq_mathlib M x] at h
  exact h

/-- Distributivity on two lists of weights, including repeated entries and
empty lists. The order of factors is fixed, so a semiring suffices. -/
theorem sum_pairwise_products {R : Type*} [Semiring R] (xs ys : List R) :
    (xs.flatMap fun x => ys.map (x * ·)).sum = xs.sum * ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.sum_append, List.sum_cons, ih, add_mul]
    have h := List.sum_map_mul_left ys id x
    simpa using congrArg (· + xs.sum * ys.sum) h

theorem integer_pairwise_products (xs ys : List Int) :
    (LGGR3.pairwiseProducts xs ys).sum = xs.sum * ys.sum :=
  sum_pairwise_products xs ys

/-- Weighted ℓ¹ weak duality. A bounded functional annihilating all permitted
repairs supplies a lower bound for the residual of each candidate. -/
theorem weighted_l1_lower_bound {ι C : Type*} [Fintype ι]
    (D : C → ι → ℚ) (z w h : ι → ℚ)
    (cycle : ∀ x, ∑ i, z i * D x i = 0) (bounded : ∀ i, |z i| ≤ w i) (x : C) :
    |∑ i, z i * h i| ≤ ∑ i, w i * |h i - D x i| := by
  calc
    |∑ i, z i * h i| = |∑ i, z i * (h i - D x i)| := by
      simp only [mul_sub, Finset.sum_sub_distrib, cycle, sub_zero]
    _ ≤ ∑ i, |z i * (h i - D x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (bounded i) (abs_nonneg _)

end LGGR
