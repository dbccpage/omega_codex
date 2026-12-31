import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.MatrixLieAlgebras.RationalSubspaces
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Dichotomy
open Matrix Submodule

variable {F E n : Type} [Field F] [Field E] [Algebra F E] [Fintype n]

theorem comp_mul_mem_of_schurProduct_mem (W : Submodule E (n → E)) (w : n → E) (h : ∀ x ∈ W, w * x ∈ W) (φ : E → E) (x : n → E)
    (hx : x ∈ W) : (fun i => φ (w i) * x i) ∈ W := by
  classical
  have (f : Polynomial E) : (fun i => f.eval (w i) * x i) ∈ W := by
    induction f using Polynomial.induction_on with
    | C c => simpa [Pi.smul_def] using W.smul_mem c hx
    | add f g hf hg => simpa [Pi.add_def, add_mul] using add_mem hf hg
    | monomial k c ih => simpa [Pi.mul_def, pow_succ, mul_assoc, mul_left_comm] using h _ ih
  convert this (Lagrange.interpolate (Finset.univ.image w) id φ) using 3 with i
  exact (Lagrange.eval_interpolate_at_node φ (Set.injOn_id _) (Finset.mem_image_of_mem w (Finset.mem_univ i))).symm

variable [DecidableEq n] {W : Submodule E (Matrix n n E)} {x : Matrix n n E} {i j k : n}

theorem mem_of_single_mem (W : Submodule E (Matrix n n E)) (h : ∀ i j, x i j ≠ 0 → single i j 1 ∈ W) : x ∈ W := by
  rw [x.matrix_eq_sum_single]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  by_cases e : x i j = 0
  · simp [e]
  · simpa using W.smul_mem (x i j) (h i j e)

def IsGraded (W : Submodule E (Matrix n n E)) : Prop := ∀ x ∈ W, ∀ i j, i ≠ j → x i j ≠ 0 → single i j 1 ∈ W

theorem isGraded_of_isSidonFamily {q : n → E} (hq : IsSidonFamily q) (h : ∀ x ∈ W, diagonal q * x - x * diagonal q ∈ W) :
    IsGraded W := by
  classical
  intro x hx i j ne nonzero
  have key (k l) : q k - q l = q i - q j ↔ i = k ∧ j = l := ⟨fun e =>
    ⟨(hq i j k l (by linear_combination -e)).resolve_left ne, (hq j i l k (by linear_combination e)).resolve_left ne.symm⟩,
    by simp +contextual⟩
  have stable (c) (hc : ofPairs c ∈ W) : ofPairs ((fun k : n × n => q k.1 - q k.2) * c) ∈ W := by
    convert h _ hc
    ext k l
    simp [sub_mul, mul_comm (q l)]
  convert mem_comap.1 (comp_mul_mem_of_schurProduct_mem (W.comap ofPairs) _ stable (if · = q i - q j then (x i j)⁻¹ else 0)
    (fun k => x k.1 k.2) hx)
  ext k l
  simp only [ofPairs_apply, key, single_apply]
  split_ifs with e
  · simp [← e.1, ← e.2, nonzero]
  · simp

variable {A : Subalgebra E (Matrix n n E)}

theorem single_mem_trans (h : single i j 1 ∈ A) (h' : single j k 1 ∈ A) : single i k 1 ∈ A := by
  simpa using mul_mem h h'

variable (F) in
structure IsGeneric (R : (Matrix n n E)ˣ) : Prop where
  eq_zero {y : Matrix n n F} (i : n) : (∀ j, lift R y i j = 0) → y = 0
  eq_smul {y : Matrix n n F} : (lift R y).IsDiag → ∃ c : F, y = c • 1

variable {R : (Matrix n n E)ˣ} (hR : IsGeneric F R)

include hR in
theorem IsGeneric.exists_smul_eq (h : ∀ l : E →ₗ[F] F, (lift R (component R l x)).IsDiag) : ∃ c : E, c • 1 = x :=
  mem_span_singleton.1 <| mem_of_component_mem F R _ fun l => by
    obtain ⟨c, e⟩ := hR.eq_smul (h l)
    rw [e, map_smul, map_one]
    exact smul_of_tower_mem _ _ (mem_span_singleton_self _)

variable [CharZero E] [Nonempty n]

section
variable (graded : IsGraded A.toSubmodule)
include graded

theorem exists_zero_row_ker_traceForm : ∃ i, ∀ x ∈ A, (∀ y ∈ A, (x * y).trace = 0) → ∀ j, x i j = 0 := by
  classical
  obtain ⟨i, -, least⟩ := Set.finite_univ.exists_minimalFor (fun i => {j | i = j ∨ single i j 1 ∈ A}) _ Set.univ_nonempty
  refine ⟨i, fun x hx h j => by_contra fun nonzero => nonzero ?_⟩
  obtain rfl | ne := eq_or_ne i j
  · have diag : diagonal x.diag ∈ A := (A.toSubmodule.sub_mem_iff_right hx).1 <| mem_of_single_mem _ fun k l e => by
      have ne : k ≠ l := by rintro rfl; simp at e
      exact graded x hx k l ne (by simpa [ne] using e)
    have inverse : diagonal (fun k => (x k k)⁻¹ * 1) ∈ A :=
      comp_mul_mem_of_schurProduct_mem (A.toSubmodule.comap (diagonalLinearMap n E E)) x.diag
        (fun v hv => (congrArg (· ∈ A) (diagonal_mul_diagonal x.diag v)).mp (A.mul_mem diag hv)) (·⁻¹) 1 A.one_mem
    have : ∑ k, (if x k k ≠ 0 then 1 else 0 : E) = 0 :=
      (Finset.sum_congr rfl fun k _ => by by_cases e : x k k = 0 <;> simp [e]).trans (h _ inverse)
    rw [Finset.sum_boole, Nat.cast_eq_zero, Finset.card_filter_eq_zero_iff] at this
    exact not_not.1 (this i (Finset.mem_univ i))
  have root : single i j 1 ∈ A := graded x hx i j ne nonzero
  simpa [trace_mul_single] using h _ <| (least (Set.mem_univ j)
    (fun k hk => .inr (hk.elim (· ▸ root) (single_mem_trans root))) (.inl rfl)).resolve_left ne.symm

variable (rational : IsRational F R A.toSubmodule)
include hR rational

theorem eq_zero_of_trace (hx : x ∈ A) (h : ∀ y ∈ A, (x * y).trace = 0) : x = 0 := by
  obtain ⟨i, hi⟩ := exists_zero_row_ker_traceForm graded
  refine mem_of_component_mem F R ⊥ fun l => ?_
  suffices component R l x = 0 by simp [this]
  refine hR.eq_zero i (hi _ (rational l x hx) fun z hz =>
    rational.le (LinearMap.ker (traceLinearMap n E E ∘ₗ .mulLeft E (lift R (component R l x)))) (fun y hy => ?_) hz)
  simp [← map_mul, ← component_mul_lift, trace_component, h _ hy]

theorem single_mem_symm (h : single i j 1 ∈ A) : single j i 1 ∈ A := by
  obtain rfl | ne := eq_or_ne j i
  · exact h
  by_contra no
  simpa using congrFun₂ (eq_zero_of_trace hR graded rational h fun y hy => by
    simpa [trace_single_mul] using mt (graded y hy j i ne) no) i j

theorem exists_smul_eq_of_commute (hx : x ∈ A) (h : ∀ y ∈ A, x * y = y * x) : ∃ c : E, c • 1 = x := by
  refine hR.exists_smul_eq fun l i j ne => by_contra fun nonzero => nonzero ?_
  have root : single i j 1 ∈ A := graded _ (rational l x hx) i j ne nonzero
  have := rational.le (LinearMap.eqLocus (.mulRight E (lift R (component R l x))) (.mulLeft E (lift R (component R l x))))
    (fun y hy => by simp [← map_mul, ← component_mul_lift, ← component_lift_mul, h _ hy])
    (single_mem_trans root (single_mem_symm hR graded rational root))
  rw [LinearMap.mem_eqLocus, ← Matrix.ext_iff] at this
  simpa [ne.symm] using this i j

theorem single_mem (h : single i j 1 ∈ A) (k l : n) : single k l 1 ∈ A := by
  classical
  have symm {i j} := single_mem_symm hR graded rational (i := i) (j := j)
  suffices ∀ k, single i k 1 ∈ A from single_mem_trans (symm (this k)) (this l)
  let e : n → E := fun k => if single i k 1 ∈ A then 1 else 0
  have mem : diagonal e ∈ A := mem_of_single_mem A.toSubmodule fun k l ne => by
    obtain ⟨rfl, hk⟩ : k = l ∧ single i k 1 ∈ A := by simpa [diagonal_apply, e] using ne
    exact single_mem_trans (symm hk) hk
  obtain ⟨c, hc⟩ := exists_smul_eq_of_commute hR graded rational mem fun y hy => Matrix.ext fun k l => by
    rw [diagonal_mul, mul_diagonal, mul_comm, mul_eq_mul_left_iff, or_iff_not_imp_right]
    obtain rfl | ne := eq_or_ne k l
    · simp
    intro nonzero
    have root : single k l 1 ∈ A := graded y hy k l ne nonzero
    exact if_congr ⟨(single_mem_trans · root), (single_mem_trans · (symm root))⟩ rfl rfl
  have constant (k) : c = e k := by simpa using congrFun₂ hc k k
  intro k
  simpa [e, h] using (constant k).symm.trans (constant j)

end

include hR in
theorem scalar_or_single_mem (graded : IsGraded W) (rational : IsRational F R W)
    (lie : ∀ x ∈ W, ∀ y ∈ W, x * y - y * x ∈ W) : (∀ x ∈ W, ∃ c : E, c • 1 = x) ∨ ∀ i j, i ≠ j → single i j 1 ∈ W := by
  have roots (x) (hx : x ∈ Algebra.adjoin E (W : Set (Matrix n n E))) : ∀ i j, i ≠ j → x i j ≠ 0 → single i j 1 ∈ W := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact graded x hx
    | algebraMap c => simp +contextual [algebraMap_matrix_apply]
    | add x y _ _ hx hy =>
      exact fun i j ne h => (ne_or_eq (x i j) 0).elim (hx i j ne) fun e => hy i j ne (by simpa [e] using h)
    | mul x y _ _ hx hy =>
      intro i j ne h
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [mul_ne_zero_iff] at hk
      obtain rfl | left := eq_or_ne i k
      · exact hy i j ne hk.2
      obtain rfl | right := eq_or_ne k j
      · exact hx i k ne hk.1
      simpa [ne.symm] using lie _ (hx i k left hk.1) _ (hy k j right hk.2)
  refine or_iff_not_imp_right.2 fun no x hx => hR.exists_smul_eq fun l i j ne => by_contra fun nonzero => ?_
  exact no fun k m h => roots _ (single_mem hR (fun x hx i j ne h => Algebra.subset_adjoin (roots x hx i j ne h))
    rational.adjoin (Algebra.subset_adjoin (graded _ (rational l x hx) i j ne nonzero)) k m) k m h (by simp)

end MainClauses.AnabelianReciprocity.ProP.Two.Dichotomy
