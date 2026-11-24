/-
  FromU0ToComputation.AlgebrizationQueryEvasion

  Core-only Lean 4.33.0 constructive reconstruction of Aaronson and Wigderson (2009),
  Lemma 4.3 ("Algebrization: A New Barrier in Complexity Theory", ACM TOCT 1(1), 2009):
  Query Evasion on the Boolean Cube.

  Inspiration provenance:
  - Blueprint inspired by `brilliant-hq/pequalnp-proofs` (`Apache-2.0`,
    commit `2b6fa22c84152fa166864e3063b738dc25911ed9`,
    `PEqualNP.Library.L063` / `PEqualNP.Library.Helpers.QueryEvasion`), which
    formalizes Lemma 4.3 on Mathlib `Field`, `MvPolynomial`, `Module.finrank`,
    and `classical` / `noncomputable` definitions.
  - This module is an independent, zero-Mathlib, choice-free (`[propext, Quot.sound]`),
    fully computable reconstruction using structural row-elimination over a
    constructive field `DecField F` and an explicit multivariate polynomial AST
    with verified monomial expansion.

  Scope:
  - Establishes constructive query evasion (`2^n <= G.length + Y.length`,
    individual degree <= 2) and its single-point oracle-extension flip corollary
    for any finite field query list `Y` with `Y.length < 2^n`.
  - Includes tightness and degree-1 necessity negative controls plus concrete
    computable witnesses over the 3-element prime field `F3`.
  - Does not settle `OWE-51` (`P` vs. `NP`).
-/

namespace FromU0ToComputation.AlgebrizationQueryEvasion

/-! ## 1. Constructive Field (`DecField`) and Elementary Laws -/

/-- A constructive field with decidable equality and zero external dependencies. -/
class DecField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  decEq : DecidableEq F
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

section FieldOps

variable {F : Type} [DecField F]

instance : DecidableEq F := DecField.decEq

def fSub (a b : F) : F := DecField.add a (DecField.neg b)

theorem add_right_neg (a : F) : DecField.add a (DecField.neg a) = DecField.zero := by
  rw [DecField.add_comm, DecField.add_left_neg]

theorem fSub_self (a : F) : fSub a a = DecField.zero :=
  add_right_neg a

theorem right_distrib (a b c : F) :
    DecField.mul (DecField.add a b) c = DecField.add (DecField.mul a c) (DecField.mul b c) := by
  rw [DecField.mul_comm, DecField.left_distrib, DecField.mul_comm c a, DecField.mul_comm c b]

theorem add_left_cancel {a b c : F} (h : DecField.add a b = DecField.add a c) : b = c := by
  have h1 := congrArg (DecField.add (DecField.neg a)) h
  rw [← DecField.add_assoc, ← DecField.add_assoc, DecField.add_left_neg,
    DecField.zero_add, DecField.zero_add] at h1
  exact h1

theorem mul_zero (a : F) : DecField.mul a DecField.zero = DecField.zero := by
  have h : DecField.add (DecField.mul a DecField.zero) (DecField.mul a DecField.zero) =
      DecField.add (DecField.mul a DecField.zero) DecField.zero := by
    rw [← DecField.left_distrib, DecField.add_zero, DecField.add_zero]
  exact add_left_cancel h

theorem zero_mul (a : F) : DecField.mul DecField.zero a = DecField.zero := by
  rw [DecField.mul_comm, mul_zero]

theorem mul_neg (a b : F) : DecField.mul a (DecField.neg b) = DecField.neg (DecField.mul a b) := by
  have h : DecField.add (DecField.mul a b) (DecField.mul a (DecField.neg b)) =
      DecField.add (DecField.mul a b) (DecField.neg (DecField.mul a b)) := by
    rw [← DecField.left_distrib, add_right_neg, mul_zero, add_right_neg]
  exact add_left_cancel h

theorem neg_mul (a b : F) : DecField.mul (DecField.neg a) b = DecField.neg (DecField.mul a b) := by
  rw [DecField.mul_comm, mul_neg, DecField.mul_comm]

theorem neg_zero : DecField.neg (DecField.zero : F) = DecField.zero := by
  have h : DecField.add (DecField.zero : F) (DecField.neg DecField.zero) =
      DecField.add DecField.zero DecField.zero := by
    rw [add_right_neg, DecField.add_zero]
  exact add_left_cancel h

theorem neg_add (a b : F) :
    DecField.neg (DecField.add a b) = DecField.add (DecField.neg a) (DecField.neg b) := by
  have h : DecField.add (DecField.add a b) (DecField.neg (DecField.add a b)) =
      DecField.add (DecField.add a b) (DecField.add (DecField.neg a) (DecField.neg b)) := by
    rw [add_right_neg]
    calc
      DecField.zero = DecField.add DecField.zero DecField.zero := by rw [DecField.add_zero]
      _ = DecField.add (DecField.add a (DecField.neg a)) (DecField.add b (DecField.neg b)) := by
            rw [add_right_neg, add_right_neg]
      _ = DecField.add a (DecField.add (DecField.neg a) (DecField.add b (DecField.neg b))) := by
            rw [DecField.add_assoc]
      _ = DecField.add a (DecField.add (DecField.add (DecField.neg a) b) (DecField.neg b)) := by
            rw [DecField.add_assoc]
      _ = DecField.add a (DecField.add (DecField.add b (DecField.neg a)) (DecField.neg b)) := by
            rw [DecField.add_comm (DecField.neg a) b]
      _ = DecField.add a (DecField.add b (DecField.add (DecField.neg a) (DecField.neg b))) := by
            rw [DecField.add_assoc]
      _ = DecField.add (DecField.add a b) (DecField.add (DecField.neg a) (DecField.neg b)) := by
            rw [DecField.add_assoc]
  exact add_left_cancel h

theorem fSub_zero (a : F) : fSub a DecField.zero = a := by
  unfold fSub
  rw [neg_zero, DecField.add_zero]

theorem mul_fSub_left (a b c : F) :
    DecField.mul a (fSub b c) = fSub (DecField.mul a b) (DecField.mul a c) := by
  unfold fSub
  rw [DecField.left_distrib, mul_neg]

theorem mul_fSub_right (a b c : F) :
    DecField.mul (fSub a b) c = fSub (DecField.mul a c) (DecField.mul b c) := by
  unfold fSub
  rw [right_distrib, neg_mul]

theorem mul_inv_elim (a c : F) (hc : c ≠ DecField.zero) :
    fSub a (DecField.mul (DecField.mul a (DecField.inv c)) c) = DecField.zero := by
  rw [DecField.mul_assoc, DecField.mul_comm (DecField.inv c) c,
    DecField.mul_inv_cancel c hc, DecField.mul_one, fSub_self]

theorem eq_of_fSub_eq_zero {a b : F} (h : fSub a b = DecField.zero) : a = b := by
  have h1 := congrArg (fun x => DecField.add x b) h
  unfold fSub at h1
  rw [DecField.add_assoc, DecField.add_left_neg, DecField.add_zero, DecField.zero_add] at h1
  exact h1

theorem mul_eq_zero_left {a c : F} (hc : c ≠ DecField.zero)
    (h : DecField.mul a c = DecField.zero) : a = DecField.zero := by
  have h1 := congrArg (fun x => DecField.mul x (DecField.inv c)) h
  rw [DecField.mul_assoc, DecField.mul_inv_cancel c hc, DecField.mul_one, zero_mul] at h1
  exact h1

def fPow (a : F) : Nat → F
  | 0 => DecField.one
  | k + 1 => DecField.mul a (fPow a k)

theorem fPow_add (a : F) (m n : Nat) :
    fPow a (m + n) = DecField.mul (fPow a m) (fPow a n) := by
  induction m with
  | zero => simp [fPow, DecField.one_mul]
  | succ m ih =>
    rw [Nat.succ_add, fPow, fPow, ih, DecField.mul_assoc]

end FieldOps

/-! ## 2. Finite Enumeration, List Sums/Products, and Partition Counting -/

def allFin : (k : Nat) → List (Fin k)
  | 0 => []
  | k + 1 => ⟨0, Nat.zero_lt_succ k⟩ :: (allFin k).map Fin.succ

theorem allFin_length (k : Nat) : (allFin k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [allFin, ih]

theorem mem_allFin {k : Nat} (i : Fin k) : i ∈ allFin k := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i with
    | mk v hv =>
      cases v with
      | zero => simp [allFin]
      | succ v =>
        simp only [allFin, List.mem_cons, List.mem_map]
        right
        exact ⟨⟨v, Nat.lt_of_succ_lt_succ hv⟩, ih ⟨v, Nat.lt_of_succ_lt_succ hv⟩, rfl⟩

theorem allFin_nodup (k : Nat) : (allFin k).Nodup := by
  induction k with
  | zero => simp [allFin]
  | succ k ih =>
    rw [allFin, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨j, _, hj⟩
      have hv := congrArg Fin.val hj
      simp at hv
    · exact ih.map Fin.succ (fun _ _ hne heq => hne (Fin.ext (Nat.succ.inj (congrArg Fin.val heq))))

def eraseDec {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: bs => if b = a then bs else b :: eraseDec a bs

theorem mem_eraseDec_of_ne {α : Type} [DecidableEq α] {a x : α} (hne : x ≠ a) :
    ∀ {l : List α}, x ∈ l → x ∈ eraseDec a l
  | [], h => by cases h
  | b :: bs, h => by
    simp only [eraseDec]
    simp only [List.mem_cons] at h
    by_cases hba : b = a
    · rw [if_pos hba]
      cases h with
      | inl hxb => exact absurd (hxb.trans hba) hne
      | inr hxbs => exact hxbs
    · rw [if_neg hba, List.mem_cons]
      cases h with
      | inl hxb => exact Or.inl hxb
      | inr hxbs => exact Or.inr (mem_eraseDec_of_ne hne hxbs)

theorem length_eraseDec_of_mem {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → (eraseDec a l).length + 1 = l.length
  | [], h => by cases h
  | b :: bs, h => by
    simp only [eraseDec, List.length_cons]
    simp only [List.mem_cons] at h
    by_cases hba : b = a
    · rw [if_pos hba]
    · rw [if_neg hba, List.length_cons]
      cases h with
      | inl hab => exact absurd hab.symm hba
      | inr habs =>
        have ih := length_eraseDec_of_mem habs
        omega

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x, x ∈ as → x ∈ eraseDec a l₂ := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact mem_eraseDec_of_ne hne (hsub x (List.mem_cons_of_mem a hx))
    have hle := nodup_length_le_of_subset hnd.2 hsub'
    have herase : (eraseDec a l₂).length + 1 = l₂.length := length_eraseDec_of_mem ha
    simp only [List.length_cons]
    omega

theorem filter_partition_length {α : Type} (p : α → Bool) :
    ∀ (l : List α), (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | a :: as => by
    have ih := filter_partition_length p as
    cases hp : p a <;> simp [List.filter, hp] <;> omega

section ListAlgebra

variable {F : Type} [DecField F]

def sumList {α : Type} : List α → (α → F) → F
  | [], _ => DecField.zero
  | a :: as, f => DecField.add (f a) (sumList as f)

def prodList {α : Type} : List α → (α → F) → F
  | [], _ => DecField.one
  | a :: as, f => DecField.mul (f a) (prodList as f)

theorem sumList_zero {α : Type} :
    ∀ (l : List α) (f : α → F), (∀ x ∈ l, f x = DecField.zero) → sumList l f = DecField.zero
  | [], _, _ => rfl
  | a :: as, f, h => by
    simp only [sumList]
    rw [h a (List.mem_cons_self ..),
      sumList_zero as f (fun x hx => h x (List.mem_cons_of_mem a hx)), DecField.zero_add]

theorem sumList_add {α : Type} :
    ∀ (l : List α) (f g : α → F),
      sumList l (fun x => DecField.add (f x) (g x)) = DecField.add (sumList l f) (sumList l g)
  | [], _, _ => by simp [sumList, DecField.zero_add]
  | a :: as, f, g => by
    simp only [sumList]
    rw [sumList_add as f g]
    calc
      DecField.add (DecField.add (f a) (g a)) (DecField.add (sumList as f) (sumList as g))
          = DecField.add (f a) (DecField.add (g a) (DecField.add (sumList as f) (sumList as g))) := by
              rw [DecField.add_assoc]
      _ = DecField.add (f a) (DecField.add (DecField.add (g a) (sumList as f)) (sumList as g)) := by
            rw [DecField.add_assoc]
      _ = DecField.add (f a) (DecField.add (DecField.add (sumList as f) (g a)) (sumList as g)) := by
            rw [DecField.add_comm (g a) (sumList as f)]
      _ = DecField.add (f a) (DecField.add (sumList as f) (DecField.add (g a) (sumList as g))) := by
            rw [DecField.add_assoc]
      _ = DecField.add (DecField.add (f a) (sumList as f)) (DecField.add (g a) (sumList as g)) := by
            rw [DecField.add_assoc]

theorem sumList_neg {α : Type} :
    ∀ (l : List α) (f : α → F),
      sumList l (fun x => DecField.neg (f x)) = DecField.neg (sumList l f)
  | [], _ => by simp [sumList, neg_zero]
  | a :: as, f => by
    simp only [sumList]
    rw [sumList_neg as f, neg_add]

theorem sumList_fSub {α : Type} (l : List α) (f g : α → F) :
    sumList l (fun x => fSub (f x) (g x)) = fSub (sumList l f) (sumList l g) := by
  unfold fSub
  rw [sumList_add, sumList_neg]

theorem sumList_mul_left {α : Type} (c : F) :
    ∀ (l : List α) (f : α → F),
      DecField.mul c (sumList l f) = sumList l (fun x => DecField.mul c (f x))
  | [], _ => mul_zero c
  | a :: as, f => by
    simp only [sumList]
    rw [DecField.left_distrib, sumList_mul_left c as f]

theorem sumList_mul_right {α : Type} (c : F) :
    ∀ (l : List α) (f : α → F),
      DecField.mul (sumList l f) c = sumList l (fun x => DecField.mul (f x) c)
  | [], _ => zero_mul c
  | a :: as, f => by
    simp only [sumList]
    rw [right_distrib, sumList_mul_right c as f]

theorem sumList_append {α : Type} :
    ∀ (l₁ l₂ : List α) (f : α → F),
      sumList (l₁ ++ l₂) f = DecField.add (sumList l₁ f) (sumList l₂ f)
  | [], l₂, _ => by simp [sumList, DecField.zero_add]
  | a :: as, l₂, f => by
    simp only [List.cons_append, sumList]
    rw [sumList_append as l₂ f, DecField.add_assoc]

theorem sumList_single {α : Type} :
    ∀ (l : List α) (a : α) (f : α → F),
      l.Nodup → a ∈ l → (∀ x ∈ l, x ≠ a → f x = DecField.zero) → sumList l f = f a
  | [], _, _, _, hmem, _ => by cases hmem
  | b :: bs, a, f, hnd, hmem, hzero => by
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons] at hmem
    simp only [sumList]
    cases hmem with
    | inl hab =>
      subst hab
      have hrest : sumList bs f = DecField.zero :=
        sumList_zero bs f (fun x hx => hzero x (List.mem_cons_of_mem a hx) (fun heq => hnd.1 (heq ▸ hx)))
      rw [hrest, DecField.add_zero]
    | inr habs =>
      have hne : b ≠ a := fun heq => hnd.1 (heq ▸ habs)
      have hfb : f b = DecField.zero := hzero b (List.mem_cons_self ..) hne
      have hrest : sumList bs f = f a :=
        sumList_single bs a f hnd.2 habs (fun x hx hxa => hzero x (List.mem_cons_of_mem b hx) hxa)
      rw [hfb, DecField.zero_add, hrest]

theorem prodList_one {α : Type} :
    ∀ (l : List α) (f : α → F), (∀ x ∈ l, f x = DecField.one) → prodList l f = DecField.one
  | [], _, _ => rfl
  | a :: as, f, h => by
    simp only [prodList]
    rw [h a (List.mem_cons_self ..),
      prodList_one as f (fun x hx => h x (List.mem_cons_of_mem a hx)), DecField.one_mul]

theorem prodList_eq_zero {α : Type} :
    ∀ (l : List α) (a : α) (f : α → F), a ∈ l → f a = DecField.zero → prodList l f = DecField.zero
  | [], _, _, hmem, _ => by cases hmem
  | b :: bs, a, f, hmem, hfa => by
    simp only [List.mem_cons] at hmem
    simp only [prodList]
    cases hmem with
    | inl hab =>
      subst hab
      rw [hfa, zero_mul]
    | inr habs =>
      rw [prodList_eq_zero bs a f habs hfa, mul_zero]

theorem prodList_mul {α : Type} :
    ∀ (l : List α) (f g : α → F),
      prodList l (fun x => DecField.mul (f x) (g x)) = DecField.mul (prodList l f) (prodList l g)
  | [], _, _ => by simp [prodList, DecField.one_mul]
  | a :: as, f, g => by
    simp only [prodList]
    rw [prodList_mul as f g]
    calc
      DecField.mul (DecField.mul (f a) (g a)) (DecField.mul (prodList as f) (prodList as g))
          = DecField.mul (f a) (DecField.mul (g a) (DecField.mul (prodList as f) (prodList as g))) := by
              rw [DecField.mul_assoc]
      _ = DecField.mul (f a) (DecField.mul (DecField.mul (g a) (prodList as f)) (prodList as g)) := by
            rw [DecField.mul_assoc]
      _ = DecField.mul (f a) (DecField.mul (DecField.mul (prodList as f) (g a)) (prodList as g)) := by
            rw [DecField.mul_comm (g a) (prodList as f)]
      _ = DecField.mul (f a) (DecField.mul (prodList as f) (DecField.mul (g a) (prodList as g))) := by
            rw [DecField.mul_assoc]
      _ = DecField.mul (DecField.mul (f a) (prodList as f)) (DecField.mul (g a) (prodList as g)) := by
            rw [DecField.mul_assoc]

end ListAlgebra

/-! ## 3. Constructive Row-Elimination Kernel Basis (Zero `Classical.choice`) -/

section KernelElimination

variable {F : Type} [DecField F]

def dot {k : Nat} (r v : Fin k → F) : F :=
  sumList (allFin k) (fun j => DecField.mul (r j) (v j))

theorem dot_sub_smul {k : Nat} (r v u : Fin k → F) (c : F) :
    dot r (fun j => fSub (v j) (DecField.mul c (u j))) =
      fSub (dot r v) (DecField.mul c (dot r u)) := by
  unfold dot
  have hterm :
      (fun j => DecField.mul (r j) (fSub (v j) (DecField.mul c (u j)))) =
      (fun j => fSub (DecField.mul (r j) (v j)) (DecField.mul c (DecField.mul (r j) (u j)))) := by
    funext j
    rw [mul_fSub_left, ← DecField.mul_assoc, DecField.mul_comm (r j) c, DecField.mul_assoc]
  rw [hterm, sumList_fSub, sumList_mul_left]

theorem dot_smul {k : Nat} (r v : Fin k → F) (c : F) :
    dot r (fun j => DecField.mul c (v j)) = DecField.mul c (dot r v) := by
  unfold dot
  rw [sumList_mul_left]
  congr 1
  funext j
  rw [← DecField.mul_assoc, DecField.mul_comm (r j) c, DecField.mul_assoc]

theorem dot_sumList {k : Nat} {α : Type} (r : Fin k → F) :
    ∀ (l : List α) (f : α → Fin k → F),
      dot r (fun j => sumList l (fun a => f a j)) = sumList l (fun a => dot r (f a))
  | [], _ => by
    unfold dot
    exact sumList_zero (allFin k) _ (fun _ _ => mul_zero _)
  | a :: as, f => by
    have ih := dot_sumList r as f
    unfold dot at ih ⊢
    simp only [sumList]
    have hterm :
        (fun j => DecField.mul (r j) (DecField.add (f a j) (sumList as (fun x => f x j)))) =
        (fun j => DecField.add (DecField.mul (r j) (f a j)) (DecField.mul (r j) (sumList as (fun x => f x j)))) := by
      funext j
      exact DecField.left_distrib _ _ _
    rw [hterm, sumList_add, ih]

/-- Constructive kernel basis for a finite list of linear constraints `rows` on `Fin k -> F`.
Every non-pivot (free) coordinate `w` carries an explicit nullspace vector `vec w hw`
satisfying `vec w hw w = 1`, zero on all other free coordinates, orthogonal to `rows`,
and `vec_complete` (uniqueness / spanning completeness of the nullspace). -/
structure KernelBasis (F : Type) [DecField F] (k : Nat) (rows : List (Fin k → F)) where
  pivots : List (Fin k)
  pivots_nodup : pivots.Nodup
  pivots_le : pivots.length ≤ rows.length
  vec : (w : Fin k) → w ∉ pivots → (Fin k → F)
  vec_diag : ∀ w hw, vec w hw w = DecField.one
  vec_free_zero : ∀ w hw u, u ∉ pivots → u ≠ w → vec w hw u = DecField.zero
  vec_orth : ∀ r ∈ rows, ∀ w hw, dot r (vec w hw) = DecField.zero
  vec_complete :
    ∀ v : Fin k → F,
      (∀ r ∈ rows, dot r v = DecField.zero) →
      (∀ u : Fin k, u ∉ pivots → v u = DecField.zero) →
      ∀ j : Fin k, v j = DecField.zero

def emptyKernelBasis (k : Nat) : KernelBasis F k [] where
  pivots := []
  pivots_nodup := List.nodup_nil
  pivots_le := Nat.le_refl 0
  vec := fun w _ j => if j = w then DecField.one else DecField.zero
  vec_diag := fun w _ => by simp
  vec_free_zero := fun w _ u _ hne => by simp [hne]
  vec_orth := fun _ hmem => by cases hmem
  vec_complete := fun v _ hfree j => hfree j (by simp)

structure PivotWitness {k : Nat} {rs : List (Fin k → F)} (r : Fin k → F)
    (kb : KernelBasis F k rs) where
  col : Fin k
  not_pivot : col ∉ kb.pivots
  dot_ne : dot r (kb.vec col not_pivot) ≠ DecField.zero

def findPivotAux {k : Nat} {rs : List (Fin k → F)} (r : Fin k → F)
    (kb : KernelBasis F k rs) : List (Fin k) → Option (PivotWitness r kb)
  | [] => none
  | p :: ps =>
    if hp : p ∉ kb.pivots then
      if hd : dot r (kb.vec p hp) ≠ DecField.zero then
        some ⟨p, hp, hd⟩
      else
        findPivotAux r kb ps
    else
      findPivotAux r kb ps

theorem findPivotAux_none {k : Nat} {rs : List (Fin k → F)} (r : Fin k → F)
    (kb : KernelBasis F k rs) :
    ∀ (l : List (Fin k)),
      findPivotAux r kb l = none →
      ∀ p ∈ l, ∀ hp : p ∉ kb.pivots, dot r (kb.vec p hp) = DecField.zero
  | [], _, _, hmem, _ => by cases hmem
  | q :: qs, hnone, p, hmem, hp => by
    simp only [findPivotAux] at hnone
    simp only [List.mem_cons] at hmem
    cases hmem with
    | inl hpq =>
      subst hpq
      rw [dif_pos hp] at hnone
      by_cases hd : dot r (kb.vec p hp) ≠ DecField.zero
      · rw [dif_pos hd] at hnone
        cases hnone
      · exact Decidable.of_not_not hd
    | inr hpqs =>
      by_cases hq : q ∉ kb.pivots
      · rw [dif_pos hq] at hnone
        by_cases hd : dot r (kb.vec q hq) ≠ DecField.zero
        · rw [dif_pos hd] at hnone
          cases hnone
        · rw [dif_neg hd] at hnone
          exact findPivotAux_none r kb qs hnone p hpqs hp
      · rw [dif_neg hq] at hnone
        exact findPivotAux_none r kb qs hnone p hpqs hp

def extendKernelBasis {k : Nat} {rs : List (Fin k → F)} (r : Fin k → F)
    (kb : KernelBasis F k rs) : KernelBasis F k (r :: rs) :=
  match hfind : findPivotAux r kb (allFin k) with
  | none =>
    { pivots := kb.pivots
      pivots_nodup := kb.pivots_nodup
      pivots_le := Nat.le_trans kb.pivots_le (Nat.le_succ _)
      vec := kb.vec
      vec_diag := kb.vec_diag
      vec_free_zero := kb.vec_free_zero
      vec_orth := by
        intro r' hr' w hw
        simp only [List.mem_cons] at hr'
        cases hr' with
        | inl heq =>
          rw [heq]
          exact findPivotAux_none r kb (allFin k) hfind w (mem_allFin w) hw
        | inr hrs =>
          exact kb.vec_orth r' hrs w hw
      vec_complete := by
        intro v horth hfree j
        exact kb.vec_complete v (fun r' hr' => horth r' (List.mem_cons_of_mem r hr')) hfree j }
  | some pw =>
    { pivots := pw.col :: kb.pivots
      pivots_nodup := List.nodup_cons.2 ⟨pw.not_pivot, kb.pivots_nodup⟩
      pivots_le := Nat.succ_le_succ kb.pivots_le
      vec := fun w hw j =>
        have hw' : w ∉ kb.pivots := fun h => hw (List.mem_cons_of_mem pw.col h)
        let coeff := DecField.mul (dot r (kb.vec w hw'))
          (DecField.inv (dot r (kb.vec pw.col pw.not_pivot)))
        fSub (kb.vec w hw' j) (DecField.mul coeff (kb.vec pw.col pw.not_pivot j))
      vec_diag := by
        intro w hw
        have hw' : w ∉ kb.pivots := fun h => hw (List.mem_cons_of_mem pw.col h)
        have hne : w ≠ pw.col := fun h => hw (h ▸ List.mem_cons_self ..)
        have hpw : kb.vec pw.col pw.not_pivot w = DecField.zero :=
          kb.vec_free_zero pw.col pw.not_pivot w hw' hne
        simp only [kb.vec_diag w hw', hpw, mul_zero, fSub_zero]
      vec_free_zero := by
        intro w hw u hu huw
        have hw' : w ∉ kb.pivots := fun h => hw (List.mem_cons_of_mem pw.col h)
        have hu' : u ∉ kb.pivots := fun h => hu (List.mem_cons_of_mem pw.col h)
        have hup : u ≠ pw.col := fun h => hu (h ▸ List.mem_cons_self ..)
        have hwu : kb.vec w hw' u = DecField.zero := kb.vec_free_zero w hw' u hu' huw
        have hpu : kb.vec pw.col pw.not_pivot u = DecField.zero :=
          kb.vec_free_zero pw.col pw.not_pivot u hu' hup
        simp only [hwu, hpu, mul_zero, fSub_zero]
      vec_orth := by
        intro r' hr' w hw
        have hw' : w ∉ kb.pivots := fun h => hw (List.mem_cons_of_mem pw.col h)
        simp only [List.mem_cons] at hr'
        cases hr' with
        | inl heq =>
          rw [heq, dot_sub_smul]
          exact mul_inv_elim (dot r (kb.vec w hw')) (dot r (kb.vec pw.col pw.not_pivot)) pw.dot_ne
        | inr hrs =>
          rw [dot_sub_smul, kb.vec_orth r' hrs w hw',
            kb.vec_orth r' hrs pw.col pw.not_pivot, mul_zero, fSub_zero]
      vec_complete := by
        intro v horth hfree j
        let d : Fin k → F :=
          fun i => fSub (v i) (DecField.mul (v pw.col) (kb.vec pw.col pw.not_pivot i))
        have hd_orth : ∀ r' ∈ rs, dot r' d = DecField.zero := by
          intro r' hr'
          dsimp [d]
          rw [dot_sub_smul, horth r' (List.mem_cons_of_mem r hr'),
            kb.vec_orth r' hr' pw.col pw.not_pivot, mul_zero, fSub_zero]
        have hd_free : ∀ u : Fin k, u ∉ kb.pivots → d u = DecField.zero := by
          intro u hu
          dsimp [d]
          by_cases hup : u = pw.col
          · subst hup
            rw [kb.vec_diag pw.col pw.not_pivot, DecField.mul_one, fSub_self]
          · have hu' : u ∉ pw.col :: kb.pivots := by
              intro hmem
              simp only [List.mem_cons] at hmem
              cases hmem with
              | inl heq => exact hup heq
              | inr hrest => exact hu hrest
            rw [hfree u hu', kb.vec_free_zero pw.col pw.not_pivot u hu hup, mul_zero, fSub_zero]
        have hv_eq : v = fun i => DecField.mul (v pw.col) (kb.vec pw.col pw.not_pivot i) := by
          funext i
          exact eq_of_fSub_eq_zero (kb.vec_complete d hd_orth hd_free i)
        have hdot0 : DecField.mul (v pw.col) (dot r (kb.vec pw.col pw.not_pivot)) = DecField.zero := by
          have hrv := horth r (List.mem_cons_self ..)
          rw [hv_eq, dot_smul] at hrv
          exact hrv
        have hvp : v pw.col = DecField.zero := mul_eq_zero_left pw.dot_ne hdot0
        have hvj := congrFun hv_eq j
        rw [hvj, hvp, zero_mul] }

/-- Constructive Gaussian elimination producing an explicit kernel basis for any finite
list of linear constraints on `Fin k -> F`. -/
def buildKernelBasis (k : Nat) : (rows : List (Fin k → F)) → KernelBasis F k rows
  | [] => emptyKernelBasis k
  | r :: rs => extendKernelBasis r (buildKernelBasis k rs)

def freeCols {k : Nat} {rows : List (Fin k → F)} (kb : KernelBasis F k rows) : List (Fin k) :=
  (allFin k).filter (fun j => decide (j ∉ kb.pivots))

theorem freeCols_nodup {k : Nat} {rows : List (Fin k → F)} (kb : KernelBasis F k rows) :
    (freeCols kb).Nodup :=
  (allFin_nodup k).filter _

theorem mem_freeCols_iff {k : Nat} {rows : List (Fin k → F)} (kb : KernelBasis F k rows)
    (w : Fin k) : w ∈ freeCols kb ↔ w ∉ kb.pivots := by
  simp [freeCols, mem_allFin]

theorem freeCols_length_add_rows_ge {k : Nat} {rows : List (Fin k → F)}
    (kb : KernelBasis F k rows) :
    k ≤ (freeCols kb).length + rows.length := by
  have hpart := filter_partition_length (fun j : Fin k => decide (j ∉ kb.pivots)) (allFin k)
  rw [allFin_length] at hpart
  have hsub : ∀ x, x ∈ (allFin k).filter (fun j => !decide (j ∉ kb.pivots)) → x ∈ kb.pivots := by
    intro x hx
    rw [List.mem_filter] at hx
    have hnot : ¬ (x ∉ kb.pivots) := by
      intro hnp
      simp [hnp] at hx
    exact Decidable.of_not_not hnot
  have hnd : ((allFin k).filter (fun j => !decide (j ∉ kb.pivots))).Nodup :=
    (allFin_nodup k).filter _
  have hle_piv : ((allFin k).filter (fun j => !decide (j ∉ kb.pivots))).length ≤ kb.pivots.length :=
    nodup_length_le_of_subset hnd hsub
  have hle_rows : kb.pivots.length ≤ rows.length := kb.pivots_le
  unfold freeCols
  omega

/-- Linear combination of the free-column kernel basis vectors weighted by `v`'s free coordinates. -/
def kernelLinearComb {k : Nat} {rows : List (Fin k → F)} (kb : KernelBasis F k rows)
    (v : Fin k → F) (j : Fin k) : F :=
  sumList (freeCols kb) fun w =>
    if hw : w ∉ kb.pivots then DecField.mul (v w) (kb.vec w hw j) else DecField.zero

/-- **Kernel Spanning Completeness:** Every vector `v : Fin k -> F` orthogonal to all
rows in `rows` equals the unique linear combination of the constructive `KernelBasis`
vectors weighted by `v`'s free-column coordinates. -/
theorem kernelBasis_span_completeness {k : Nat} {rows : List (Fin k → F)}
    (kb : KernelBasis F k rows) (v : Fin k → F)
    (horth : ∀ r ∈ rows, dot r v = DecField.zero) :
    ∀ j : Fin k, v j = kernelLinearComb kb v j := by
  let d : Fin k → F := fun i => fSub (v i) (kernelLinearComb kb v i)
  have hd_orth : ∀ r ∈ rows, dot r d = DecField.zero := by
    intro r hr
    have hdot_comb : dot r (kernelLinearComb kb v) = DecField.zero := by
      unfold kernelLinearComb
      rw [dot_sumList]
      refine sumList_zero (freeCols kb) _ ?_
      intro w _
      by_cases hw : w ∉ kb.pivots
      · have hfn :
            (fun j => if hw' : w ∉ kb.pivots then DecField.mul (v w) (kb.vec w hw' j) else DecField.zero) =
            (fun j => DecField.mul (v w) (kb.vec w hw j)) := by
          funext j
          simp [hw]
        rw [hfn, dot_smul, kb.vec_orth r hr w hw, mul_zero]
      · have hfn :
            (fun j => if hw' : w ∉ kb.pivots then DecField.mul (v w) (kb.vec w hw' j) else DecField.zero) =
            (fun _ => DecField.zero) := by
          funext j
          simp [hw]
        rw [hfn]
        unfold dot
        exact sumList_zero (allFin k) _ (fun _ _ => mul_zero _)
    have hfn_d : d = fun i => fSub (v i) (DecField.mul DecField.one (kernelLinearComb kb v i)) := by
      funext i
      simp [d, DecField.one_mul]
    rw [hfn_d, dot_sub_smul, horth r hr, hdot_comb, mul_zero, fSub_zero]
  have hd_free : ∀ u : Fin k, u ∉ kb.pivots → d u = DecField.zero := by
    intro u hu
    dsimp [d]
    unfold kernelLinearComb
    have hmem : u ∈ freeCols kb := (mem_freeCols_iff kb u).2 hu
    have hsingle := sumList_single (freeCols kb) u
      (fun w => if hw : w ∉ kb.pivots then DecField.mul (v w) (kb.vec w hw u) else DecField.zero)
      (freeCols_nodup kb) hmem
      (by
        intro w _ hne
        by_cases hw : w ∉ kb.pivots
        · rw [dif_pos hw, kb.vec_free_zero w hw u hu (Ne.symm hne), mul_zero]
        · rw [dif_neg hw])
    rw [hsingle, dif_pos hu, kb.vec_diag u hu, DecField.mul_one, fSub_self]
  intro j
  exact eq_of_fSub_eq_zero (kb.vec_complete d hd_orth hd_free j)

end KernelElimination

/-! ## 4. Computable Bijection Between `Fin (2 ^ n)` and `Fin n -> Bool` -/

def bitAt (m : Nat) : Nat → Bool
  | 0 => m % 2 == 1
  | i + 1 => bitAt (m / 2) i

def bitsOfFin (n : Nat) (m : Fin (2 ^ n)) : Fin n → Bool :=
  fun i => bitAt m.val i.val

def bitsToNat : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, z =>
    (if z ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + 2 * bitsToNat n (fun i => z i.succ)

theorem bitsToNat_lt : ∀ (n : Nat) (z : Fin n → Bool), bitsToNat n z < 2 ^ n
  | 0, _ => by simp [bitsToNat]
  | n + 1, z => by
    have ih := bitsToNat_lt n (fun i => z i.succ)
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    simp only [bitsToNat]
    cases z ⟨0, Nat.zero_lt_succ n⟩ <;> simp <;> omega

def finOfBits (n : Nat) (z : Fin n → Bool) : Fin (2 ^ n) :=
  ⟨bitsToNat n z, bitsToNat_lt n z⟩

theorem bitAt_bitsToNat :
    ∀ (n : Nat) (z : Fin n → Bool) (i : Fin n), bitAt (bitsToNat n z) i.val = z i
  | 0, _, i => Fin.elim0 i
  | n + 1, z, ⟨v, hv⟩ => by
    cases v with
    | zero =>
      simp only [bitsToNat, bitAt]
      cases hz : z ⟨0, Nat.zero_lt_succ n⟩
      · change ((0 + 2 * bitsToNat n (fun i => z i.succ)) % 2 == 1) = false
        rw [Nat.zero_add, Nat.mul_mod_right]
        rfl
      · change ((1 + 2 * bitsToNat n (fun i => z i.succ)) % 2 == 1) = true
        rw [Nat.add_mul_mod_self_left]
        rfl
    | succ v =>
      simp only [bitsToNat, bitAt]
      have hdiv :
          ((if z ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
              2 * bitsToNat n (fun i => z i.succ)) / 2 =
            bitsToNat n (fun i => z i.succ) := by
        cases hz : z ⟨0, Nat.zero_lt_succ n⟩
        · change (0 + 2 * bitsToNat n (fun i => z i.succ)) / 2 = bitsToNat n (fun i => z i.succ)
          rw [Nat.zero_add, Nat.mul_div_right _ (by decide)]
        · change (1 + 2 * bitsToNat n (fun i => z i.succ)) / 2 = bitsToNat n (fun i => z i.succ)
          rw [Nat.add_mul_div_left _ _ (by decide)]
          exact Nat.zero_add _
      rw [hdiv]
      exact bitAt_bitsToNat n (fun i => z i.succ) ⟨v, Nat.lt_of_succ_lt_succ hv⟩

theorem bitsToNat_bitAt :
    ∀ (n m : Nat), m < 2 ^ n → bitsToNat n (fun i => bitAt m i.val) = m
  | 0, m, hm => by
    simp only [Nat.pow_zero] at hm
    simp only [bitsToNat]
    omega
  | n + 1, m, hm => by
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hhalf : m / 2 < 2 ^ n := by omega
    have ih := bitsToNat_bitAt n (m / 2) hhalf
    have hstep : (fun i : Fin n => bitAt m i.succ.val) = (fun i : Fin n => bitAt (m / 2) i.val) := by
      funext i
      rfl
    have hmod : (if (m % 2 == 1) = true then 1 else 0) = m % 2 := by
      have hlt : m % 2 < 2 := Nat.mod_lt m (by decide)
      cases hrem : m % 2 with
      | zero => rfl
      | succ r =>
        have hr : r = 0 := by omega
        subst hr
        rfl
    simp only [bitsToNat]
    rw [hstep, ih]
    change (if (m % 2 == 1) = true then 1 else 0) + 2 * (m / 2) = m
    rw [hmod]
    omega

theorem bitsOfFin_finOfBits (n : Nat) (z : Fin n → Bool) :
    bitsOfFin n (finOfBits n z) = z := by
  funext i
  exact bitAt_bitsToNat n z i

theorem finOfBits_bitsOfFin (n : Nat) (m : Fin (2 ^ n)) :
    finOfBits n (bitsOfFin n m) = m := by
  apply Fin.ext
  exact bitsToNat_bitAt n m.val m.isLt

theorem bitsOfFin_injective (n : Nat) : Function.Injective (bitsOfFin n) := by
  intro a b h
  have h' := congrArg (finOfBits n) h
  rwa [finOfBits_bitsOfFin, finOfBits_bitsOfFin] at h'

instance instDecEqCube (n : Nat) : DecidableEq (Fin n → Bool) := fun a b =>
  if h : finOfBits n a = finOfBits n b then
    isTrue (by
      have h' := congrArg (bitsOfFin n) h
      rwa [bitsOfFin_finOfBits, bitsOfFin_finOfBits] at h')
  else
    isFalse (fun hab => h (hab ▸ rfl))

/-! ## 5. Multivariate Polynomial AST, Individual Degree, and Monomial Expansion -/

inductive PolyExpr (n : Nat) (F : Type) where
  | const : F → PolyExpr n F
  | var : Fin n → PolyExpr n F
  | add : PolyExpr n F → PolyExpr n F → PolyExpr n F
  | mul : PolyExpr n F → PolyExpr n F → PolyExpr n F

section PolyAlgebra

variable {F : Type} [DecField F]

def evalPoly {n : Nat} (x : Fin n → F) : PolyExpr n F → F
  | .const c => c
  | .var i => x i
  | .add p q => DecField.add (evalPoly x p) (evalPoly x q)
  | .mul p q => DecField.mul (evalPoly x p) (evalPoly x q)

def degOf {n : Nat} (i : Fin n) : PolyExpr n F → Nat
  | .const _ => 0
  | .var j => if i = j then 1 else 0
  | .add p q => max (degOf i p) (degOf i q)
  | .mul p q => degOf i p + degOf i q

/-- Explicit monomial-list expansion showing syntactic `degOf` bounds every actual
monomial exponent without cancellation ambiguity. -/
def zeroMonom (n : Nat) : Fin n → Nat := fun _ => 0

def unitMonom {n : Nat} (j : Fin n) : Fin n → Nat := fun i => if i = j then 1 else 0

def addMonom {n : Nat} (e₁ e₂ : Fin n → Nat) : Fin n → Nat := fun i => e₁ i + e₂ i

def expandPoly {n : Nat} : PolyExpr n F → List ((Fin n → Nat) × F)
  | .const c => [(zeroMonom n, c)]
  | .var j => [(unitMonom j, DecField.one)]
  | .add p q => expandPoly p ++ expandPoly q
  | .mul p q =>
    (expandPoly p).flatMap fun t₁ =>
      (expandPoly q).map fun t₂ => (addMonom t₁.1 t₂.1, DecField.mul t₁.2 t₂.2)

def evalMonom {n : Nat} (x : Fin n → F) (e : Fin n → Nat) : F :=
  prodList (allFin n) (fun i => fPow (x i) (e i))

def evalExpanded {n : Nat} (x : Fin n → F) (terms : List ((Fin n → Nat) × F)) : F :=
  sumList terms (fun t => DecField.mul t.2 (evalMonom x t.1))

theorem evalMonom_zero {n : Nat} (x : Fin n → F) :
    evalMonom x (zeroMonom n) = DecField.one := by
  unfold evalMonom zeroMonom
  exact prodList_one (allFin n) _ (fun _ _ => rfl)

theorem evalMonom_unit {n : Nat} (x : Fin n → F) (j : Fin n) :
    evalMonom x (unitMonom j) = x j := by
  unfold evalMonom unitMonom
  have haux :
      ∀ (l : List (Fin n)), l.Nodup →
        prodList l (fun i => fPow (x i) (if i = j then 1 else 0)) =
          if j ∈ l then x j else DecField.one := by
    intro l hnd
    induction l with
    | nil => simp [prodList]
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      simp only [prodList, List.mem_cons]
      by_cases haj : a = j
      · subst haj
        have hnot : a ∉ as := hnd.1
        rw [ih hnd.2, if_neg hnot]
        simp [fPow, DecField.mul_one]
      · have hne : a ≠ j := haj
        have hne' : j ≠ a := Ne.symm haj
        rw [ih hnd.2]
        simp [hne, hne', fPow, DecField.one_mul]
  have h := haux (allFin n) (allFin_nodup n)
  simpa [mem_allFin j] using h

theorem evalMonom_add {n : Nat} (x : Fin n → F) (e₁ e₂ : Fin n → Nat) :
    evalMonom x (addMonom e₁ e₂) = DecField.mul (evalMonom x e₁) (evalMonom x e₂) := by
  unfold evalMonom addMonom
  have hfn :
      (fun i => fPow (x i) (e₁ i + e₂ i)) =
      (fun i => DecField.mul (fPow (x i) (e₁ i)) (fPow (x i) (e₂ i))) := by
    funext i
    exact fPow_add (x i) (e₁ i) (e₂ i)
  rw [hfn, prodList_mul]

theorem evalExpanded_map_mul {n : Nat} (x : Fin n → F) (t₁ : (Fin n → Nat) × F)
    (ts : List ((Fin n → Nat) × F)) :
    evalExpanded x (ts.map fun t₂ => (addMonom t₁.1 t₂.1, DecField.mul t₁.2 t₂.2)) =
      DecField.mul (DecField.mul t₁.2 (evalMonom x t₁.1)) (evalExpanded x ts) := by
  induction ts with
  | nil => simp [evalExpanded, sumList, mul_zero]
  | cons t₂ rest ih =>
    simp only [List.map_cons, evalExpanded, sumList] at ih ⊢
    rw [ih, evalMonom_add, DecField.left_distrib]
    congr 1
    calc
      DecField.mul (DecField.mul t₁.2 t₂.2) (DecField.mul (evalMonom x t₁.1) (evalMonom x t₂.1))
          = DecField.mul t₁.2 (DecField.mul t₂.2 (DecField.mul (evalMonom x t₁.1) (evalMonom x t₂.1))) := by
              rw [DecField.mul_assoc]
      _ = DecField.mul t₁.2 (DecField.mul (DecField.mul t₂.2 (evalMonom x t₁.1)) (evalMonom x t₂.1)) := by
            rw [DecField.mul_assoc]
      _ = DecField.mul t₁.2 (DecField.mul (DecField.mul (evalMonom x t₁.1) t₂.2) (evalMonom x t₂.1)) := by
            rw [DecField.mul_comm t₂.2 (evalMonom x t₁.1)]
      _ = DecField.mul t₁.2 (DecField.mul (evalMonom x t₁.1) (DecField.mul t₂.2 (evalMonom x t₂.1))) := by
            rw [DecField.mul_assoc]
      _ = DecField.mul (DecField.mul t₁.2 (evalMonom x t₁.1)) (DecField.mul t₂.2 (evalMonom x t₂.1)) := by
            rw [DecField.mul_assoc]

theorem evalExpanded_flatMap_mul {n : Nat} (x : Fin n → F)
    (ts₁ ts₂ : List ((Fin n → Nat) × F)) :
    evalExpanded x (ts₁.flatMap fun t₁ => ts₂.map fun t₂ => (addMonom t₁.1 t₂.1, DecField.mul t₁.2 t₂.2)) =
      DecField.mul (evalExpanded x ts₁) (evalExpanded x ts₂) := by
  induction ts₁ with
  | nil => simp [evalExpanded, sumList, zero_mul]
  | cons t₁ rest ih =>
    simp only [List.flatMap_cons]
    unfold evalExpanded
    rw [sumList_append]
    change DecField.add
      (evalExpanded x (ts₂.map fun t₂ => (addMonom t₁.1 t₂.1, DecField.mul t₁.2 t₂.2)))
      (evalExpanded x (rest.flatMap fun t₁ => ts₂.map fun t₂ => (addMonom t₁.1 t₂.1, DecField.mul t₁.2 t₂.2))) =
      DecField.mul (sumList (t₁ :: rest) (fun t => DecField.mul t.2 (evalMonom x t.1))) (evalExpanded x ts₂)
    rw [evalExpanded_map_mul, ih, sumList, right_distrib]
    rfl

theorem evalExpanded_expandPoly {n : Nat} (x : Fin n → F) (p : PolyExpr n F) :
    evalExpanded x (expandPoly p) = evalPoly x p := by
  induction p with
  | const c =>
    simp [expandPoly, evalExpanded, sumList, evalMonom_zero, DecField.mul_one,
      DecField.add_zero, evalPoly]
  | var j =>
    simp [expandPoly, evalExpanded, sumList, evalMonom_unit, DecField.one_mul,
      DecField.add_zero, evalPoly]
  | add p q ihp ihq =>
    simp only [expandPoly, evalExpanded, evalPoly] at ihp ihq ⊢
    rw [sumList_append, ihp, ihq]
  | mul p q ihp ihq =>
    simp only [expandPoly, evalPoly]
    rw [evalExpanded_flatMap_mul, ihp, ihq]

theorem expandPoly_deg_le {n : Nat} (p : PolyExpr n F) :
    ∀ t ∈ expandPoly p, ∀ i : Fin n, t.1 i ≤ degOf i p := by
  induction p with
  | const c =>
    intro t ht i
    simp only [expandPoly, List.mem_singleton] at ht
    subst ht
    simp [zeroMonom, degOf]
  | var j =>
    intro t ht i
    simp only [expandPoly, List.mem_singleton] at ht
    subst ht
    simp [unitMonom, degOf]
  | add p q ihp ihq =>
    intro t ht i
    simp only [expandPoly, List.mem_append] at ht
    simp only [degOf]
    cases ht with
    | inl hp => exact Nat.le_trans (ihp t hp i) (Nat.le_max_left _ _)
    | inr hq => exact Nat.le_trans (ihq t hq i) (Nat.le_max_right _ _)
  | mul p q ihp ihq =>
    intro t ht i
    simp only [expandPoly, List.mem_flatMap, List.mem_map] at ht
    rcases ht with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
    simp only [addMonom, degOf]
    exact Nat.add_le_add (ihp t₁ ht₁ i) (ihq t₂ ht₂ i)

def sumPoly {n : Nat} {α : Type} : List α → (α → PolyExpr n F) → PolyExpr n F
  | [], _ => .const DecField.zero
  | a :: as, f => .add (f a) (sumPoly as f)

def prodPoly {n : Nat} {α : Type} : List α → (α → PolyExpr n F) → PolyExpr n F
  | [], _ => .const DecField.one
  | a :: as, f => .mul (f a) (prodPoly as f)

theorem evalPoly_sumPoly {n : Nat} {α : Type} (x : Fin n → F) :
    ∀ (l : List α) (f : α → PolyExpr n F),
      evalPoly x (sumPoly l f) = sumList l (fun a => evalPoly x (f a))
  | [], _ => rfl
  | a :: as, f => by simp [sumPoly, evalPoly, sumList, evalPoly_sumPoly x as f]

theorem evalPoly_prodPoly {n : Nat} {α : Type} (x : Fin n → F) :
    ∀ (l : List α) (f : α → PolyExpr n F),
      evalPoly x (prodPoly l f) = prodList l (fun a => evalPoly x (f a))
  | [], _ => rfl
  | a :: as, f => by simp [prodPoly, evalPoly, prodList, evalPoly_prodPoly x as f]

theorem degOf_sumPoly_le {n : Nat} {α : Type} (i : Fin n) (d : Nat) :
    ∀ (l : List α) (f : α → PolyExpr n F),
      (∀ a ∈ l, degOf i (f a) ≤ d) → degOf i (sumPoly l f) ≤ d
  | [], _, _ => Nat.zero_le d
  | a :: as, f, h => by
    simp only [sumPoly, degOf]
    exact Nat.max_le.2 ⟨h a (List.mem_cons_self ..),
      degOf_sumPoly_le i d as f (fun b hb => h b (List.mem_cons_of_mem a hb))⟩

theorem degOf_prodPoly_le_sum {n : Nat} {α : Type} (i : Fin n) :
    ∀ (l : List α) (f : α → PolyExpr n F) (b : α → Nat),
      (∀ a ∈ l, degOf i (f a) ≤ b a) →
      degOf i (prodPoly l f) ≤ (l.map b).foldr (· + ·) 0
  | [], _, _, _ => Nat.le_refl 0
  | a :: as, f, b, h => by
    simp only [prodPoly, degOf, List.map_cons, List.foldr_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (degOf_prodPoly_le_sum i as f b (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem foldr_indicator_le_one {α : Type} [DecidableEq α] (i : α) :
    ∀ (l : List α), l.Nodup → (l.map fun j => if i = j then 1 else 0).foldr (· + ·) 0 ≤ 1
  | [], _ => Nat.zero_le 1
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.foldr_cons]
    by_cases hia : i = a
    · subst hia
      have hzero : ∀ (m : List α), i ∉ m →
          (m.map fun j => if i = j then 1 else 0).foldr (· + ·) 0 = 0 := by
        intro m hm
        induction m with
        | nil => rfl
        | cons x xs ih =>
          have hix : i ≠ x := fun h => hm (h ▸ List.mem_cons_self ..)
          have hxs : i ∉ xs := fun h => hm (List.mem_cons_of_mem x h)
          simp [hix, ih hxs]
      rw [if_pos rfl, hzero as hnd.1]
      exact Nat.le_refl 1
    · rw [if_neg hia, Nat.zero_add]
      exact foldr_indicator_le_one i as hnd.2

/-! ## 6. Multilinear Cube Indicators and Interpolation -/

def cubePt {n : Nat} (z : Fin n → Bool) : Fin n → F :=
  fun i => if z i then DecField.one else DecField.zero

def cubeFac {n : Nat} (z : Fin n → Bool) (j : Fin n) : PolyExpr n F :=
  if z j then .var j else .add (.const DecField.one) (.mul (.const (DecField.neg DecField.one)) (.var j))

def cubeDelta {n : Nat} (z : Fin n → Bool) : PolyExpr n F :=
  prodPoly (allFin n) (cubeFac z)

theorem degOf_cubeFac_le {n : Nat} (z : Fin n → Bool) (i j : Fin n) :
    degOf i (cubeFac (F := F) z j) ≤ if i = j then 1 else 0 := by
  unfold cubeFac
  cases z j <;> simp [degOf]

theorem degOf_cubeDelta_le {n : Nat} (z : Fin n → Bool) (i : Fin n) :
    degOf i (cubeDelta (F := F) z) ≤ 1 := by
  unfold cubeDelta
  have h1 := degOf_prodPoly_le_sum i (allFin n) (cubeFac (F := F) z)
    (fun j => if i = j then 1 else 0) (fun j _ => degOf_cubeFac_le z i j)
  exact Nat.le_trans h1 (foldr_indicator_le_one i (allFin n) (allFin_nodup n))

theorem evalPoly_cubeFac_eq {n : Nat} (z z' : Fin n → Bool) (j : Fin n) :
    evalPoly (cubePt (F := F) z') (cubeFac z j) =
      if z' j = z j then DecField.one else DecField.zero := by
  unfold cubeFac cubePt
  cases hzj : z j <;> cases hz'j : z' j
  · simp [evalPoly, hz'j, mul_zero, DecField.add_zero]
  · simp [evalPoly, hz'j, DecField.mul_one, add_right_neg]
  · simp [evalPoly, hz'j]
  · simp [evalPoly, hz'j]

theorem evalPoly_cubeDelta {n : Nat} (z z' : Fin n → Bool) :
    evalPoly (cubePt (F := F) z') (cubeDelta z) =
      if z' = z then DecField.one else DecField.zero := by
  unfold cubeDelta
  rw [evalPoly_prodPoly]
  by_cases h : z' = z
  · subst h
    rw [if_pos rfl]
    exact prodList_one (allFin n) _ (fun j _ => by simp [evalPoly_cubeFac_eq])
  · rw [if_neg h]
    have hex : ∃ i : Fin n, z' i ≠ z i := by
      have haux : ∀ (l : List (Fin n)), (∃ i ∈ l, z' i ≠ z i) ∨ (∀ i ∈ l, z' i = z i) := by
        intro l
        induction l with
        | nil => right; intro _ hm; cases hm
        | cons a as ih =>
          by_cases ha : z' a = z a
          · cases ih with
            | inl h1 =>
              rcases h1 with ⟨i, hi, hne⟩
              exact Or.inl ⟨i, List.mem_cons_of_mem a hi, hne⟩
            | inr h2 =>
              right
              intro i hi
              simp only [List.mem_cons] at hi
              cases hi with
              | inl heq => subst heq; exact ha
              | inr has => exact h2 i has
          · exact Or.inl ⟨a, List.mem_cons_self .., ha⟩
      cases haux (allFin n) with
      | inl h1 =>
        rcases h1 with ⟨i, _, hne⟩
        exact ⟨i, hne⟩
      | inr h2 =>
        exfalso
        exact h (funext fun i => h2 i (mem_allFin i))
    rcases hex with ⟨i, hi⟩
    refine prodList_eq_zero (allFin n) i _ (mem_allFin i) ?_
    rw [evalPoly_cubeFac_eq, if_neg hi]

def cubeInterp {n : Nat} (g : Fin (2 ^ n) → F) : PolyExpr n F :=
  sumPoly (allFin (2 ^ n)) (fun m => .mul (.const (g m)) (cubeDelta (bitsOfFin n m)))

theorem degOf_cubeInterp_le {n : Nat} (g : Fin (2 ^ n) → F) (i : Fin n) :
    degOf i (cubeInterp g) ≤ 1 := by
  unfold cubeInterp
  refine degOf_sumPoly_le i 1 (allFin (2 ^ n)) _ ?_
  intro m _
  simp only [degOf, Nat.zero_add]
  exact degOf_cubeDelta_le (bitsOfFin n m) i

theorem evalPoly_cubeInterp_eq_dot {n : Nat} (g : Fin (2 ^ n) → F) (y : Fin n → F) :
    evalPoly y (cubeInterp g) = dot (fun m => evalPoly y (cubeDelta (bitsOfFin n m))) g := by
  unfold cubeInterp dot
  rw [evalPoly_sumPoly]
  congr 1
  funext m
  simp only [evalPoly]
  exact DecField.mul_comm _ _

theorem evalPoly_cubeInterp_cubePt {n : Nat} (g : Fin (2 ^ n) → F) (z' : Fin n → Bool) :
    evalPoly (cubePt z') (cubeInterp g) = g (finOfBits n z') := by
  unfold cubeInterp
  rw [evalPoly_sumPoly]
  have hsingle := sumList_single (allFin (2 ^ n)) (finOfBits n z')
    (fun m => evalPoly (cubePt z') (.mul (.const (g m)) (cubeDelta (bitsOfFin n m))))
    (allFin_nodup (2 ^ n)) (mem_allFin (finOfBits n z'))
    (by
      intro m _ hne
      simp only [evalPoly]
      rw [evalPoly_cubeDelta]
      have hneBits : z' ≠ bitsOfFin n m := by
        intro heq
        apply hne
        have := congrArg (finOfBits n) heq
        rw [finOfBits_bitsOfFin] at this
        exact this.symm
      rw [if_neg hneBits, mul_zero])
  rw [hsingle]
  simp only [evalPoly, evalPoly_cubeDelta, bitsOfFin_finOfBits]
  simp [DecField.mul_one]

/-! ## 7. Main Theorem: Aaronson–Wigderson Lemma 4.3 (Constructive Query Evasion) -/

def queryRow {n : Nat} (y : Fin n → F) : Fin (2 ^ n) → F :=
  fun m => evalPoly y (cubeDelta (bitsOfFin n m))

def evasionKernel {n : Nat} (Y : List (Fin n → F)) :
    KernelBasis F (2 ^ n) (Y.map queryRow) :=
  buildKernelBasis (2 ^ n) (Y.map queryRow)

/-- Computable list of Boolean cube points `w` that admit a degree-<=2 evasion polynomial
vanishing on `Y`. -/
def evasionCubePoints {n : Nat} (Y : List (Fin n → F)) : List (Fin n → Bool) :=
  (freeCols (evasionKernel Y)).map (bitsOfFin n)

/-- Explicit degree-<=2 polynomial vanishing on `Y` and restricting to the indicator of `w`. -/
def evasionPoly {n : Nat} (Y : List (Fin n → F)) (m : Fin (2 ^ n))
    (hm : m ∉ (evasionKernel Y).pivots) : PolyExpr n F :=
  .mul (cubeInterp ((evasionKernel Y).vec m hm)) (cubeDelta (bitsOfFin n m))

theorem evasionPoly_deg_le {n : Nat} (Y : List (Fin n → F)) (m : Fin (2 ^ n))
    (hm : m ∉ (evasionKernel Y).pivots) (i : Fin n) :
    degOf i (evasionPoly Y m hm) ≤ 2 := by
  unfold evasionPoly
  simp only [degOf]
  have h1 := degOf_cubeInterp_le ((evasionKernel Y).vec m hm) i
  have h2 := degOf_cubeDelta_le (F := F) (bitsOfFin n m) i
  omega

theorem evasionPoly_vanishes_on_queries {n : Nat} (Y : List (Fin n → F)) (m : Fin (2 ^ n))
    (hm : m ∉ (evasionKernel Y).pivots) :
    ∀ y ∈ Y, evalPoly y (evasionPoly Y m hm) = DecField.zero := by
  intro y hy
  unfold evasionPoly
  simp only [evalPoly]
  rw [evalPoly_cubeInterp_eq_dot]
  have hrow : queryRow y ∈ Y.map queryRow := List.mem_map.2 ⟨y, hy, rfl⟩
  have hzero := (evasionKernel Y).vec_orth (queryRow y) hrow m hm
  unfold queryRow at hzero
  rw [hzero, zero_mul]

theorem evasionPoly_indicator_on_cube {n : Nat} (Y : List (Fin n → F)) (m : Fin (2 ^ n))
    (hm : m ∉ (evasionKernel Y).pivots) (z : Fin n → Bool) :
    evalPoly (cubePt z) (evasionPoly Y m hm) =
      if z = bitsOfFin n m then DecField.one else DecField.zero := by
  unfold evasionPoly
  simp only [evalPoly, evalPoly_cubeInterp_cubePt, evalPoly_cubeDelta]
  by_cases h : z = bitsOfFin n m
  · subst h
    rw [if_pos rfl, finOfBits_bitsOfFin, (evasionKernel Y).vec_diag m hm, DecField.one_mul]
  · rw [if_neg h, mul_zero]

/-- **Aaronson–Wigderson (2009) Lemma 4.3 (Constructive, Zero-Mathlib Core Reconstruction):**
For any constructive field `F`, dimension `n`, and finite query list `Y` in `F^n`,
all but at most `Y.length` Boolean cube points `w` (enumerated explicitly as a `Nodup` list `G`
with `2^n <= G.length + Y.length`) admit a concrete multivariate polynomial `p` whose syntactic
and expanded monomial degrees are at most `2` in every variable, which vanishes identically on `Y`,
and which restricts on `{0, 1}^n` to the exact indicator of `w`. -/
theorem aaronson_wigderson_query_evasion (n : Nat) (Y : List (Fin n → F)) :
    ∃ G : List (Fin n → Bool),
      G.Nodup ∧
      2 ^ n ≤ G.length + Y.length ∧
      ∀ w ∈ G,
        ∃ p : PolyExpr n F,
          (∀ i : Fin n, degOf i p ≤ 2) ∧
          (∀ t ∈ expandPoly p, ∀ i : Fin n, t.1 i ≤ 2) ∧
          (∀ y ∈ Y, evalPoly y p = DecField.zero) ∧
          (∀ z : Fin n → Bool,
            evalPoly (cubePt z) p = if z = w then DecField.one else DecField.zero) := by
  refine ⟨evasionCubePoints Y, ?_, ?_, ?_⟩
  · exact (freeCols_nodup (evasionKernel Y)).map (bitsOfFin n)
      (fun _ _ hne heq => hne (bitsOfFin_injective n heq))
  · unfold evasionCubePoints
    rw [List.length_map]
    have h := freeCols_length_add_rows_ge (evasionKernel Y)
    simpa [List.length_map] using h
  · intro w hw
    unfold evasionCubePoints at hw
    rw [List.mem_map] at hw
    rcases hw with ⟨m, hmFree, rfl⟩
    have hm : m ∉ (evasionKernel Y).pivots := (mem_freeCols_iff (evasionKernel Y) m).1 hmFree
    refine ⟨evasionPoly Y m hm, evasionPoly_deg_le Y m hm, ?_,
      evasionPoly_vanishes_on_queries Y m hm, evasionPoly_indicator_on_cube Y m hm⟩
    intro t ht i
    exact Nat.le_trans (expandPoly_deg_le (evasionPoly Y m hm) t ht i)
      (evasionPoly_deg_le Y m hm i)

/-! ## 8. Algebrization Oracle-Extension Flip Corollary & Negative Controls -/

/-- **Algebrization Oracle-Flip Corollary:**
Whenever an algebraic oracle algorithm makes `Y.length < 2^n` queries to a low-degree
extension `ext` of a Boolean oracle `A : (Fin n -> Bool) -> Bool`, there exist a cube point `w`
and a perturbed extension `ext'` (of individual degree `<= max (degOf i ext) 2`) that agrees
identically with `ext` on all queries `y ∈ Y` and on all cube points `z ≠ w`, while flipping
the Boolean value at `w`. -/
theorem algebrizing_oracle_flip_evading_queries (n : Nat)
    (A : (Fin n → Bool) → Bool) (ext : PolyExpr n F)
    (hExt : ∀ z : Fin n → Bool,
      evalPoly (cubePt z) ext = if A z then DecField.one else DecField.zero)
    (Y : List (Fin n → F)) (hY : Y.length < 2 ^ n) :
    ∃ (w : Fin n → Bool) (ext' : PolyExpr n F),
      (∀ i : Fin n, degOf i ext' ≤ max (degOf i ext) 2) ∧
      (∀ y ∈ Y, evalPoly y ext' = evalPoly y ext) ∧
      (∀ z : Fin n → Bool,
        evalPoly (cubePt z) ext' =
          if (if z = w then !A w else A z) then DecField.one else DecField.zero) := by
  rcases aaronson_wigderson_query_evasion (F := F) n Y with ⟨G, _, hcard, hG⟩
  have hpos : 0 < G.length := by omega
  cases hGcons : G with
  | nil =>
    rw [hGcons] at hpos
    cases hpos
  | cons w ws =>
    have hw : w ∈ G := by rw [hGcons]; exact List.mem_cons_self ..
    rcases hG w hw with ⟨p, hdeg, _, hvan, hind⟩
    cases hAw : A w with
    | false =>
      refine ⟨w, .add ext p, ?_, ?_, ?_⟩
      · intro i
        simp only [degOf]
        exact Nat.max_le.2 ⟨Nat.le_max_left _ _, Nat.le_trans (hdeg i) (Nat.le_max_right _ _)⟩
      · intro y hy
        simp only [evalPoly, hvan y hy, DecField.add_zero]
      · intro z
        simp only [evalPoly, hExt z, hind z]
        by_cases hzw : z = w
        · subst hzw
          simp [hAw, DecField.zero_add]
        · simp [hzw, DecField.add_zero]
    | true =>
      refine ⟨w, .add ext (.mul (.const (DecField.neg DecField.one)) p), ?_, ?_, ?_⟩
      · intro i
        simp only [degOf, Nat.zero_add]
        exact Nat.max_le.2 ⟨Nat.le_max_left _ _, Nat.le_trans (hdeg i) (Nat.le_max_right _ _)⟩
      · intro y hy
        simp only [evalPoly, hvan y hy, mul_zero, DecField.add_zero]
      · intro z
        simp only [evalPoly, hExt z, hind z]
        by_cases hzw : z = w
        · subst hzw
          simp [hAw, DecField.mul_one, add_right_neg]
        · simp [hzw, mul_zero, DecField.add_zero]

/-- **Tightness Negative Control:** If the query list `Y` directly queries the cube point `cubePt w`,
no polynomial of any degree can vanish on `Y` and return `1` at `cubePt w`. -/
theorem queried_cube_point_cannot_evade (n : Nat) (Y : List (Fin n → F))
    (w : Fin n → Bool) (hmem : cubePt (F := F) w ∈ Y) :
    ¬ ∃ p : PolyExpr n F,
      (∀ y ∈ Y, evalPoly y p = DecField.zero) ∧ evalPoly (cubePt w) p = DecField.one := by
  rintro ⟨p, hvan, hone⟩
  have hzero := hvan (cubePt w) hmem
  exact DecField.zero_ne_one (hzero.symm.trans hone)

end PolyAlgebra

/-! ## 9. Concrete Prime Field `F3`, Degree-1 Countermodel, and Zero-Axiom Witnesses -/

def f3Add (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
def f3Neg (a : Fin 3) : Fin 3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
def f3Mul (a b : Fin 3) : Fin 3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
def f3Inv (a : Fin 3) : Fin 3 := a

instance instDecFieldF3 : DecField (Fin 3) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := f3Add
  neg := f3Neg
  mul := f3Mul
  inv := f3Inv
  decEq := inferInstance
  zero_ne_one := by decide
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

/-- **Degree-1 Necessity Countermodel (Zero Axioms):**
Over `F3`, on `n = 1` with the single off-cube query `y = 2`, no affine (degree-<=1)
polynomial `c0 + c1 * x` can simultaneously restrict to the indicator of `true` on `{0, 1}`
and vanish at `y = 2`. Hence individual degree `2` in Lemma 4.3 is minimal. -/
theorem degree_one_cannot_evade_off_cube_f3 :
    ∀ c0 c1 : Fin 3,
      let p : PolyExpr 1 (Fin 3) :=
        .add (.const c0) (.mul (.const c1) (.var ⟨0, by decide⟩))
      evalPoly (fun _ => (⟨0, by decide⟩ : Fin 3)) p = ⟨0, by decide⟩ →
      evalPoly (fun _ => (⟨1, by decide⟩ : Fin 3)) p = ⟨1, by decide⟩ →
      evalPoly (fun _ => (⟨2, by decide⟩ : Fin 3)) p ≠ ⟨0, by decide⟩ := by
  decide

/-- **Explicit Degree-2 Evasion Witness over `F3` (Zero Axioms):**
For `n = 1` and off-cube query `y = 2` over `F3`, `x * (2 + 2 * x)` (= `x * (2 - x) = 2x - x^2`)
has syntactic degree `2`, vanishes at `0` and `2`, and equals `1` at `1`. -/
def f3Deg2Witness : PolyExpr 1 (Fin 3) :=
  .mul (.var ⟨0, by decide⟩)
    (.add (.const ⟨2, by decide⟩) (.mul (.const ⟨2, by decide⟩) (.var ⟨0, by decide⟩)))

theorem f3_deg2_witness_checks :
    degOf ⟨0, by decide⟩ f3Deg2Witness = 2 ∧
    evalPoly (fun _ => (⟨0, by decide⟩ : Fin 3)) f3Deg2Witness = ⟨0, by decide⟩ ∧
    evalPoly (fun _ => (⟨1, by decide⟩ : Fin 3)) f3Deg2Witness = ⟨1, by decide⟩ ∧
    evalPoly (fun _ => (⟨2, by decide⟩ : Fin 3)) f3Deg2Witness = ⟨0, by decide⟩ := by
  decide

/-- **Executable `n = 2` Evasion Set Witness over `F3` (Core Footprint: `[Quot.sound, propext]`):**
With `n = 2` and single off-cube query `Y = [(2, 2)]` over `F3`, the constructive RREF
engine returns `3` evading cube points (`4 <= 3 + 1`). Executable kernel check within the
permitted core footprint (depends on `[Quot.sound, propext]` via evaluated helpers). -/
theorem f3_n2_single_query_evasion_length :
    (evasionCubePoints (F := Fin 3) (n := 2) [fun _ => ⟨2, by decide⟩]).length = 3 := by
  decide

/-- **Executable `n = 2` Full-Cube Exhaustion Witness over `F3` (Core Footprint: `[Quot.sound, propext]`):**
Querying all `4` Boolean cube points leaves `0` evading points (`4 <= 0 + 4` is tight).
Executable kernel check within the permitted core footprint (`[Quot.sound, propext]`). -/
theorem f3_n2_full_cube_evasion_empty :
    (evasionCubePoints (F := Fin 3) (n := 2)
      ((allFin 4).map fun m => cubePt (F := Fin 3) (bitsOfFin 2 m))).length = 0 := by
  decide

end FromU0ToComputation.AlgebrizationQueryEvasion
