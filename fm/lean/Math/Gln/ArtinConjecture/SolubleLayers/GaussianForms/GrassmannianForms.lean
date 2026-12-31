import Mathlib
namespace ArtinSoluble.Lin
open Matrix Polynomial
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {ι m n p q : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]

inductive IsForm : (Matrix m n K → K) → Prop
  | det (c : K) (C : Matrix n m K) : IsForm fun w => c * (1 + w * C).det
  | add {f g} : IsForm f → IsForm g → IsForm fun w => f w + g w

def Blk (r : m → ι) (s : n → ι) (w : Matrix m n K) : Prop := ∀ i j, r i ≠ s j → w i j = 0

theorem Blk.smul {r : m → ι} {s : n → ι} {w : Matrix m n K} (h : Blk r s w) (x : K) : Blk r s (x • w) :=
  fun i j e => by simp [h i j e]
theorem Blk.add {r : m → ι} {s : n → ι} {w v : Matrix m n K} (h : Blk r s w) (h' : Blk r s v) : Blk r s (w + v) :=
  fun i j e => by simp [h i j e, h' i j e]
theorem Blk.sub {r : m → ι} {s : n → ι} {w v : Matrix m n K} (h : Blk r s w) (h' : Blk r s v) : Blk r s (w - v) :=
  fun i j e => by simp [h i j e, h' i j e]
theorem Blk.one {s : m → ι} : Blk s s (1 : Matrix m m K) :=
  fun _ _ e => one_apply_ne fun h => e (h ▸ rfl)

theorem IsForm.congr {f g : Matrix m n K → K} (h : IsForm f) (e : ∀ w, f w = g w) : IsForm g :=
  (_root_.funext e : f = g) ▸ h
theorem isForm_const (c : K) : IsForm fun _ : Matrix m n K => c := (IsForm.det c 0).congr (by simp)
theorem IsForm.smul {f : Matrix m n K → K} (h : IsForm f) (a : K) : IsForm fun w => a * f w := by
  induction h with
  | det c C => exact (IsForm.det (a * c) C).congr fun w => by ring
  | add _ _ h1 h2 => exact (h1.add h2).congr fun w => by ring
theorem isForm_sum (s : Finset ι) {f : ι → Matrix m n K → K} (h : ∀ i ∈ s, IsForm (f i)) :
    IsForm fun w => ∑ i ∈ s, f i w := by
  classical
  induction s using Finset.induction with
  | empty => exact isForm_const 0
  | insert a s ha ih =>
    exact ((h a (by simp)).add (ih fun i hi => h i (by simp [hi]))).congr fun w => by simp [ha]

theorem eval_det' (H : Matrix m m K[X]) (x : K) : H.det.eval x = (H.map (eval x)).det :=
  (evalRingHom x).map_det H

theorem IsForm.poly {f : Matrix m n K → K} (h : IsForm f) (H : Matrix m n K[X]) :
    ∃ P : K[X], ∀ x, P.eval x = f (H.map (eval x)) := by
  induction h with
  | det c D =>
    refine ⟨C c * (1 + H * D.map C).det, fun x => ?_⟩
    rw [eval_mul, eval_C, eval_det']; congr 2; ext i j
    simp [Matrix.mul_apply, eval_finsetSum, Matrix.one_apply, apply_ite (eval x)]
  | add _ _ h1 h2 =>
    obtain ⟨P, hP⟩ := h1; obtain ⟨Q, hQ⟩ := h2
    exact ⟨P + Q, by simp [hP, hQ]⟩

theorem IsForm.line {f : Matrix m n K → K} (h : IsForm f) (w v : Matrix m n K) :
    ∃ P : K[X], ∀ x, P.eval x = f (w + x • v) := by
  obtain ⟨P, hP⟩ := h.poly (of fun i j => C (w i j) + C (v i j) * X)
  exact ⟨P, fun x => by rw [hP]; congr 1; ext i j; simp [mul_comm x]⟩

theorem IsForm.ray {f : Matrix m m K → K} (h : IsForm f) :
    ∃ (top : K) (lin : Matrix m m K →ₗ[K] K), ∀ w, ∃ P : K[X], (∀ x, P.eval x = f (x • w)) ∧
      P.natDegree ≤ Fintype.card m ∧ P.coeff (Fintype.card m) = top * w.det ∧ P.coeff 1 = lin w := by
  induction h with
  | det c D =>
    refine ⟨c * D.det, c • (traceLinearMap m K K).comp (LinearMap.mulRight K D), fun w =>
      ⟨C c * ((X : K[X]) • (w * D).map C + (1 : Matrix m m K).map C).det, fun x => ?_, ?_, ?_, ?_⟩⟩
    · rw [eval_mul, eval_C, eval_det']; simp only [Matrix.smul_mul]; congr 2; ext i j
      simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, eval_add, eval_mul, eval_C, eval_X, add_comm]
    · exact (natDegree_C_mul_le _ _).trans (natDegree_det_X_add_C_le _ _)
    · rw [coeff_C_mul, coeff_det_X_add_C_card, det_mul]; ring
    · rw [coeff_C_mul, Matrix.map_one _ C_0 C_1, add_comm, coeff_det_one_add_X_smul_one]; rfl
  | add _ _ h1 h2 =>
    obtain ⟨a, l, h1⟩ := h1; obtain ⟨b, k, h2⟩ := h2
    refine ⟨a + b, l + k, fun w => ?_⟩
    obtain ⟨P, p1, p2, p3, p4⟩ := h1 w; obtain ⟨Q, q1, q2, q3, q4⟩ := h2 w
    exact ⟨P + Q, by simp [p1, q1], natDegree_add_le_of_degree_le p2 q2, by simp [p3, q3, add_mul], by simp [p4, q4]⟩

variable [Infinite K]

theorem poly_eq {f P Q : K[X]} (hf : f ≠ 0) (h : ∀ x, f.eval x ≠ 0 → P.eval x = Q.eval x) : P = Q := by
  refine mul_left_cancel₀ hf (Polynomial.funext fun x => ?_)
  by_cases e : f.eval x = 0
  · simp [e]
  · simp [h x e]

theorem isForm_det (A : Matrix p p K) (P : Matrix p m K) (Q : Matrix n p K) :
    IsForm fun w : Matrix m n K => (A + P * w * Q).det := by
  classical
  have key : ∀ A : Matrix p p K, A.det ≠ 0 → IsForm fun w : Matrix m n K => (A + P * w * Q).det := fun A hA =>
    (IsForm.det A.det (Q * A⁻¹ * P)).congr fun w => by
      rw [Matrix.mul_assoc P, det_add_mul _ _ hA.isUnit]; simp only [Matrix.mul_assoc]
  obtain ⟨s, hs, hc⟩ := (finite_setOf_isRoot (charpoly_monic (-A)).ne_zero).infinite_compl.exists_subset_card_eq (Fintype.card p + 1)
  refine (isForm_sum s fun x hx => (key (scalar p x + A) ?_).smul ((Lagrange.basis s id x).eval 0)).congr fun w => ?_
  · simpa [eval_charpoly] using hs hx
  · have := congrArg (eval 0) (Lagrange.eq_interpolate (f := (-(A + P * w * Q)).charpoly) (s := s) (v := id) (Set.injOn_id _)
      (by rw [charpoly_degree_eq_dim, hc]; exact_mod_cast Nat.lt_succ_self _))
    simp only [eval_charpoly, sub_neg_eq_add, map_zero, zero_add, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, id] at this
    rw [this]; exact Finset.sum_congr rfl fun x _ => by rw [add_assoc, mul_comm]

theorem IsForm.comp {f : Matrix p q K → K} (h : IsForm f) (A : Matrix p q K) (P : Matrix p m K) (Q : Matrix n q K) :
    IsForm fun w : Matrix m n K => f (A + P * w * Q) := by
  induction h with
  | det c C => exact ((isForm_det (1 + A * C) P (Q * C)).smul c).congr fun w => by simp [Matrix.add_mul, Matrix.mul_assoc, add_assoc]
  | add _ _ h1 h2 => exact h1.add h2

theorem isForm_minor (a : p → m) (b : p → n) : IsForm fun w : Matrix m n K => (w.submatrix a b).det :=
  (isForm_det 0 ((1 : Matrix m m K).submatrix a id) ((1 : Matrix n n K).submatrix id b)).congr fun w => by
    congr 1; ext i j; simp [Matrix.mul_apply, Matrix.one_apply]

theorem isForm_entry (i : m) (j : n) : IsForm fun w : Matrix m n K => w i j :=
  (isForm_minor (fun _ : Unit => i) fun _ => j).congr fun w => by rw [det_unique]; rfl

theorem isForm_adj (i j : m) : IsForm fun w : Matrix m m K => w.adjugate i j :=
  (isForm_det (single j i 1) (diagonal fun k => if k = j then 0 else 1) 1).congr fun w => by
    rw [adjugate_apply]; congr 1; ext a b
    by_cases h : a = j <;> simp [updateRow_apply, Matrix.single_apply, h, Pi.single_apply, eq_comm]
    simp [Ne.symm h]

theorem IsForm.affine {f : Matrix m n K → K} (h : IsForm f) (w : Matrix m n K) (x : m → K) (y : n → K) (t : K) :
    f (w + t • vecMulVec x y) = f w + t * (f (w + vecMulVec x y) - f w) := by
  have key : ∀ g : Matrix Unit Unit K → K, IsForm g → g (t • 1) = g 0 + t * (g 1 - g 0) := by
    intro g hg
    induction hg with
    | det c C => simp only [det_unique]; simp; ring
    | add _ _ h1 h2 => linear_combination h1 + h2
  simpa [vecMulVec_eq Unit] using key _ (h.comp w (replicateCol Unit x) (replicateRow Unit y))

end ArtinSoluble.Lin
