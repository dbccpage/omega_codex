import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Convex.Mul
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# QUIP: finite statements behind the reading state

AuthorityEffect: None. These are statements about finite matrices, functions
and graphs. None of them says anything about what a text means.
-/

namespace Quip

universe u

open Matrix

section State

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The state `A * B` and the Gram matrix `B * A` have equal traces of every
positive power, hence equal purity. For a reading set, `B` is the conjugate
transpose of `A`, whose columns are the weighted feature vectors. -/
theorem trace_pow_gram {R : Type*} [CommRing R] (A : Matrix m n R) (B : Matrix n m R) (k : ℕ) :
    trace ((A * B) ^ (k + 1)) = trace ((B * A) ^ (k + 1)) := by
  have h : ∀ j : ℕ, (A * B) ^ j * A = A * (B * A) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Matrix.mul_assoc, ih, pow_succ']; simp only [Matrix.mul_assoc]
  rw [pow_succ, ← Matrix.mul_assoc, h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

/-- Every invertible change of coordinates leaves the characteristic polynomial
unchanged. Rotations and sign flips are special cases, so no function of the
eigenvalues, entropy and purity included, can be healed this way. -/
theorem charpoly_conj {R : Type*} [CommRing R] (U V rho : Matrix n n R) (h : V * U = 1) :
    (U * rho * V).charpoly = rho.charpoly := by
  rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, h, Matrix.mul_one]

omit [Fintype n] [DecidableEq n] in
/-- Flipping the sign of a whole branch does not change its term at all. -/
theorem branch_sign_invisible (v : n → ℝ) : vecMulVec (-v) (-v) = vecMulVec v v := by
  ext i j
  simp [vecMulVec_apply]

/-- Purity as the sum of squared entries. -/
def purity (X : Matrix n n ℝ) : ℝ := ∑ i, ∑ j, X i j ^ 2

omit [DecidableEq n] in
theorem purity_eq_trace (X : Matrix n n ℝ) (h : X.IsSymm) : purity X = trace (X * X) := by
  unfold purity trace
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [diag_apply, mul_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [h.apply i j, sq]

omit [DecidableEq n] in
/-- A reply sorts the state into parts that average back to it. The expected
purity after the reply is at least the purity before. -/
theorem expected_purity_ge {ι : Type*} [Fintype ι] (q : ι → ℝ) (rho : ι → Matrix n n ℝ)
    (h0 : ∀ a, 0 ≤ q a) (h1 : ∑ a, q a = 1) :
    purity (∑ a, q a • rho a) ≤ ∑ a, q a * purity (rho a) := by
  have key : ∀ i j, (∑ a, q a • rho a) i j ^ 2 ≤ ∑ a, q a * rho a i j ^ 2 := by
    intro i j
    have := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le (t := Finset.univ) (w := q)
      (p := fun a => rho a i j) (fun a _ => h0 a) h1 (fun a _ => Set.mem_univ _)
    simpa [Matrix.sum_apply, smul_eq_mul] using this
  calc purity (∑ a, q a • rho a) ≤ ∑ i, ∑ j, ∑ a, q a * rho a i j ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
    _ = ∑ a, q a * purity (rho a) := by
        simp only [purity, Finset.mul_sum]
        calc _ = ∑ i, ∑ a, ∑ j, q a * rho a i j ^ 2 :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := Finset.sum_comm

/-- With no off-diagonal terms, purity is the ordinary collision probability. -/
theorem purity_diagonal (p : n → ℝ) : purity (diagonal p) = ∑ i, p i ^ 2 := by
  unfold purity
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [diagonal_apply_ne' _ hj]
  · simp

/-- Three wrong answers and two right ones. Keeping only the largest eigenvector
gives purity 1 and weight 0 on the right answer. -/
theorem pure_and_wrong :
    let mixed : Matrix (Fin 2) (Fin 2) ℝ := !![3/5, 0; 0, 2/5]
    let kept : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    purity mixed < purity kept ∧ purity kept = 1 ∧ mixed 1 1 = 2/5 ∧ kept 1 1 = 0 := by
  simp only [purity, Fin.sum_univ_two]
  norm_num

end State

section Compression

/-- A protected fact `d` can be read from the compressed text exactly when no two
texts with the same compression differ in `d`. -/
theorem fact_survives_iff {X Y D : Type*} [Nonempty D] (phi : X → Y) (d : X → D) :
    (∃ read : Y → D, ∀ x, read (phi x) = d x) ↔ ∀ x x', phi x = phi x' → d x = d x' := by
  classical
  constructor
  · rintro ⟨r, hr⟩ x x' h
    rw [← hr, ← hr, h]
  · intro h
    refine ⟨fun y => if hy : ∃ x, phi x = y then d hy.choose else Classical.arbitrary D, fun x => ?_⟩
    have hx : ∃ x', phi x' = phi x := ⟨x, rfl⟩
    simp only [hx, dite_true]
    exact h _ _ hx.choose_spec

/-- Dropping the negation from a two-field text loses it for every reader. -/
theorem dropped_negation_unreadable :
    ¬ ∃ read : Bool → Bool, ∀ x : Bool × Bool, read x.2 = x.1 := by
  rintro ⟨r, h⟩
  have a := h (true, true)
  have b := h (false, true)
  simp_all

end Compression

section Contradiction

variable {V : Type*} (G : SimpleGraph V) (s : V → V → ZMod 2)

/-- Sum of the signs along a walk. 1 is a contradiction, 0 an agreement. -/
def walkSign {G : SimpleGraph V} (s : V → V → ZMod 2) : {u v : V} → G.Walk u v → ZMod 2
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ p => s u w + walkSign s p

theorem walkSign_append {G : SimpleGraph V} {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkSign s (p.append q) = walkSign s p + walkSign s q := by
  induction p with
  | nil => simp [walkSign]
  | cons h p ih => simp [walkSign, ih, add_assoc]

theorem walkSign_potential {G : SimpleGraph V} (g : V → ZMod 2)
    (h : ∀ u v, G.Adj u v → s u v = g u + g v) {u v : V} (p : G.Walk u v) :
    walkSign s p = g u + g v := by
  induction p with
  | nil => simp [walkSign, CharTwo.add_self_eq_zero]
  | @cons a b c hab p ih =>
    rw [walkSign, ih, h _ _ hab]
    have : g b + g b = 0 := CharTwo.add_self_eq_zero _
    linear_combination this

/-- Yes/no claims split into two camps exactly when every closed walk has an even
number of contradictions. -/
theorem two_camps_iff :
    (∃ g : V → ZMod 2, ∀ u v, G.Adj u v → s u v = g u + g v) ↔
      ∀ (u : V) (p : G.Walk u u), walkSign s p = 0 := by
  classical
  constructor
  · rintro ⟨g, hg⟩ u p
    rw [walkSign_potential s g hg p, CharTwo.add_self_eq_zero]
  · intro h
    let root : V → V := fun v => (G.connectedComponentMk v).out
    have reach : ∀ v, G.Reachable (root v) v := fun v =>
      SimpleGraph.ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))
    let g : V → ZMod 2 := fun v => walkSign s (reach v).some
    refine ⟨g, fun u v huv => ?_⟩
    have hr : root u = root v := by
      simp only [root, SimpleGraph.ConnectedComponent.sound huv.reachable]
    -- any two walks with the same ends have the same sign
    have same : ∀ {a b : V} (p q : G.Walk a b), walkSign s p = walkSign s q := by
      intro a b p q
      have e1 := h a (p.append q.reverse)
      have e2 := h a (q.append q.reverse)
      rw [walkSign_append] at e1 e2
      exact add_right_cancel (e1.trans e2.symm)
    have key : walkSign s (((reach u).some.append (.cons huv .nil)).copy hr rfl) = g v := same _ _
    have cp : ∀ {a a' b : V} (p : G.Walk a b) (e : a = a'),
        walkSign s (p.copy e rfl) = walkSign s p := by
      intro a a' b p e; subst e; rfl
    rw [cp, walkSign_append] at key
    simp only [walkSign, add_zero] at key
    have : g u + g u = 0 := CharTwo.add_self_eq_zero _
    change g u + s u v = g v at key
    linear_combination key - this

/-- Open answers can be grouped exactly when no contradiction joins two answers
linked by a chain of agreements. `A` is agreement, `C` is contradiction. -/
theorem groups_iff {V : Type u} (A : SimpleGraph V) (C : V → V → Prop) :
    (∃ (K : Type u) (g : V → K), (∀ u v, A.Adj u v → g u = g v) ∧ ∀ u v, C u v → g u ≠ g v) ↔
      ∀ u v, C u v → ¬ A.Reachable u v := by
  constructor
  · rintro ⟨K, g, ha, hc⟩ u v huv ⟨p⟩
    refine hc u v huv ?_
    clear huv
    induction p with
    | nil => rfl
    | cons h _ ih => exact (ha _ _ h).trans ih
  · intro h
    exact ⟨A.ConnectedComponent, A.connectedComponentMk,
      fun u v huv => SimpleGraph.ConnectedComponent.sound huv.reachable,
      fun u v huv e => h u v huv (SimpleGraph.ConnectedComponent.exact e)⟩

/-- Three mutually exclusive answers have distinct groups but no two camps. The
sign test alone would report this consistent set as a fault. -/
theorem exclusive_triangle :
    (∃ g : Fin 3 → Fin 3, ∀ u v, u ≠ v → g u ≠ g v) ∧
      ¬ ∃ g : Fin 3 → ZMod 2, ∀ u v, u ≠ v → (1 : ZMod 2) = g u + g v :=
  ⟨⟨id, fun _ _ h => h⟩, by decide⟩

end Contradiction

end Quip

#print axioms Quip.trace_pow_gram
#print axioms Quip.charpoly_conj
#print axioms Quip.branch_sign_invisible
#print axioms Quip.purity_eq_trace
#print axioms Quip.expected_purity_ge
#print axioms Quip.purity_diagonal
#print axioms Quip.pure_and_wrong
#print axioms Quip.fact_survives_iff
#print axioms Quip.dropped_negation_unreadable
#print axioms Quip.two_camps_iff
#print axioms Quip.groups_iff
#print axioms Quip.exclusive_triangle
