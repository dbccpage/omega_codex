/-
  Aleph/IR/ContextualCongruence.lean
  Ledger IDs: A01 (maximal demand-preserving congruence), A03 (demand monotonicity).
  Novelty note (Part 4 audit): coincides with Słomiński's syntactic congruence
  `Θ_D = Syn(R_D)` in universal algebra.
  Core Lean 4 only (`import Init`). Zero `sorry`, zero `admit`, zero custom axioms.
-/

import Init

namespace Aleph.IR

/-- Evaluation of a finite word of unary context generators. -/
def evalWord {S Op : Type} (act : Op → S → S) : List Op → S → S
  | [], s => s
  | f :: fs, s => evalWord act fs (act f s)

@[simp] theorem evalWord_nil {S Op : Type} (act : Op → S → S) (s : S) :
    evalWord act [] s = s := rfl

@[simp] theorem evalWord_cons {S Op : Type} (act : Op → S → S)
    (f : Op) (fs : List Op) (s : S) :
    evalWord act (f :: fs) s = evalWord act fs (act f s) := rfl

theorem evalWord_append {S Op : Type} (act : Op → S → S)
    (l₁ l₂ : List Op) (s : S) :
    evalWord act (l₁ ++ l₂) s = evalWord act l₂ (evalWord act l₁ s) := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons f fs ih =>
      exact ih (act f s)

/-- Indexed family of observations on a state carrier `S`. -/
structure Demand (S : Type) where
  idx : Type
  out : idx → Type
  obs : ∀ i : idx, S → out i

/-- Contextual observational equivalence induced by `D` under `act`. -/
def equivD {S Op : Type} (act : Op → S → S) (D : Demand S) (a b : S) : Prop :=
  ∀ (i : D.idx) (c : List Op), D.obs i (evalWord act c a) = D.obs i (evalWord act c b)

theorem equivD_refl {S Op : Type} (act : Op → S → S) (D : Demand S) (a : S) :
    equivD act D a a :=
  fun _ _ => rfl

theorem equivD_symm {S Op : Type} (act : Op → S → S) (D : Demand S)
    {a b : S} (h : equivD act D a b) : equivD act D b a :=
  fun i c => (h i c).symm

theorem equivD_trans {S Op : Type} (act : Op → S → S) (D : Demand S)
    {a b c : S} (hab : equivD act D a b) (hbc : equivD act D b c) :
    equivD act D a c :=
  fun i ctx => (hab i ctx).trans (hbc i ctx)

theorem equivD_equivalence {S Op : Type} (act : Op → S → S) (D : Demand S) :
    Equivalence (equivD act D) where
  refl := equivD_refl act D
  symm := equivD_symm act D
  trans := equivD_trans act D

/-- Stability under every unary generator (`equivD` is a congruence). -/
theorem equivD_congr {S Op : Type} (act : Op → S → S) (D : Demand S)
    {a b : S} (h : equivD act D a b) (f : Op) :
    equivD act D (act f a) (act f b) :=
  fun i c => h i (f :: c)

/-- A01 (Maximality): every congruence preserving `D.obs` is contained in `equivD`. -/
theorem equivD_maximal {S Op : Type} (act : Op → S → S) (D : Demand S)
    (R : S → S → Prop)
    (hOp : ∀ (f : Op) (a b : S), R a b → R (act f a) (act f b))
    (hObs : ∀ (i : D.idx) (a b : S), R a b → D.obs i a = D.obs i b)
    {a b : S} (hab : R a b) : equivD act D a b := by
  have hctx : ∀ (c : List Op) (x y : S), R x y →
      R (evalWord act c x) (evalWord act c y) := by
    intro c
    induction c with
    | nil => intro x y h; exact h
    | cons f fs ih => intro x y h; exact ih (act f x) (act f y) (hOp f x y h)
  intro i c
  exact hObs i _ _ (hctx c a b hab)

/-- Disjoint union of two demand families. -/
def Demand.union {S : Type} (D₁ D₂ : Demand S) : Demand S where
  idx := D₁.idx ⊕ D₂.idx
  out := fun i => match i with
    | .inl j => D₁.out j
    | .inr j => D₂.out j
  obs := fun i => match i with
    | .inl j => D₁.obs j
    | .inr j => D₂.obs j

/-- A03: adding demands intersects the contextual congruences. -/
theorem equivD_union {S Op : Type} (act : Op → S → S) (D₁ D₂ : Demand S) (a b : S) :
    equivD act (D₁.union D₂) a b ↔ equivD act D₁ a b ∧ equivD act D₂ a b := by
  constructor
  · intro h
    exact ⟨fun i c => h (Sum.inl i) c, fun i c => h (Sum.inr i) c⟩
  · rintro ⟨h₁, h₂⟩ i c
    cases i with
    | inl j => exact h₁ j c
    | inr j => exact h₂ j c

theorem equivD_mono_left {S Op : Type} (act : Op → S → S) (D₁ D₂ : Demand S)
    {a b : S} (h : equivD act (D₁.union D₂) a b) : equivD act D₁ a b :=
  ((equivD_union act D₁ D₂ a b).mp h).1

theorem equivD_mono_right {S Op : Type} (act : Op → S → S) (D₁ D₂ : Demand S)
    {a b : S} (h : equivD act (D₁.union D₂) a b) : equivD act D₂ a b :=
  ((equivD_union act D₁ D₂ a b).mp h).2

end Aleph.IR
