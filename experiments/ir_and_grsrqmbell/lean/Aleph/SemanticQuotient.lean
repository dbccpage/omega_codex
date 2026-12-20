/-
  Aleph/SemanticQuotient.lean
  Ledger IDs: A01 (factorization of `π : S → Q_D` through a sound encoder), A02 (exact obstruction certificate).
  Core Lean 4 only (`import Init` via sibling module).
  Zero `sorry`, zero `admit`, zero custom axioms.
-/

import Aleph.ContextualCongruence

namespace Aleph.IR

/-- Setoid induced by contextual observational equivalence. -/
def equivDSetoid {S Op : Type} (act : Op → S → S) (D : Demand S) : Setoid S where
  r := equivD act D
  iseqv := equivD_equivalence act D

/-- Coarsest sound compositional quotient carrier `Q_D = S / ≡_D`. -/
def Q {S Op : Type} (act : Op → S → S) (D : Demand S) : Type :=
  Quotient (equivDSetoid act D)

/-- Canonical projection `π : S → Q_D`. -/
def piQ {S Op : Type} (act : Op → S → S) (D : Demand S) (a : S) : Q act D :=
  Quotient.mk (equivDSetoid act D) a

/-- Induced unary operation on `Q_D`. -/
def actQ {S Op : Type} (act : Op → S → S) (D : Demand S) (f : Op) : Q act D → Q act D :=
  Quotient.lift (fun a => piQ act D (act f a))
    (fun _ _ h => Quotient.sound (equivD_congr act D h f))

/-- Induced observation on `Q_D`. -/
def obsQ {S Op : Type} (act : Op → S → S) (D : Demand S) (i : D.idx) : Q act D → D.out i :=
  Quotient.lift (D.obs i) (fun _ _ h => h i [])

/-- Evaluation of a word of operations on `Q_D`. -/
def evalQ {S Op : Type} (act : Op → S → S) (D : Demand S) : List Op → Q act D → Q act D
  | [], q => q
  | f :: fs, q => evalQ act D fs (actQ act D f q)

@[simp] theorem actQ_mk {S Op : Type} (act : Op → S → S) (D : Demand S)
    (f : Op) (a : S) :
    actQ act D f (piQ act D a) = piQ act D (act f a) := rfl

@[simp] theorem obsQ_mk {S Op : Type} (act : Op → S → S) (D : Demand S)
    (i : D.idx) (a : S) :
    obsQ act D i (piQ act D a) = D.obs i a := rfl

theorem evalQ_mk {S Op : Type} (act : Op → S → S) (D : Demand S)
    (c : List Op) (a : S) :
    evalQ act D c (piQ act D a) = piQ act D (evalWord act c a) := by
  induction c generalizing a with
  | nil => rfl
  | cons f fs ih =>
      exact ih (act f a)

theorem quotient_sound {S Op : Type} (act : Op → S → S) (D : Demand S)
    (i : D.idx) (c : List Op) (a : S) :
    obsQ act D i (evalQ act D c (piQ act D a)) = D.obs i (evalWord act c a) := by
  rw [evalQ_mk]
  rfl

/-- An encoding `q : S → R` is sound for `(act, D)` when equal encodings imply `equivD`. -/
def Sound {S Op R : Type} (act : Op → S → S) (D : Demand S) (q : S → R) : Prop :=
  ∀ a b : S, q a = q b → equivD act D a b

/-- A02: Exact obstruction certificate witnessing unsoundness of `q`. -/
structure ObstructionReceipt {S Op R : Type}
    (act : Op → S → S) (D : Demand S) (q : S → R) where
  source_a : S
  source_b : S
  equal_encoding : q source_a = q source_b
  demand_idx : D.idx
  context : List Op
  unequal_results :
    D.obs demand_idx (evalWord act context source_a) ≠
    D.obs demand_idx (evalWord act context source_b)

/-- A02: `q` is unsound if and only if an `ObstructionReceipt` exists. -/
theorem unsound_iff_obstruction {S Op R : Type}
    (act : Op → S → S) (D : Demand S) (q : S → R) :
    ¬ Sound act D q ↔ Nonempty (ObstructionReceipt act D q) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    apply h
    intro a b hq i c
    apply Classical.byContradiction
    intro hdiff
    exact hne ⟨⟨a, b, hq, i, c, hdiff⟩⟩
  · rintro ⟨r⟩ hS
    exact r.unequal_results (hS r.source_a r.source_b r.equal_encoding r.demand_idx r.context)

/-- A01: for a surjective sound encoder `q`, the projection satisfies `π = h ∘ q`
for a unique `h`. Soundness is `ker(q) ⊆ ≡_D`. -/
theorem sound_surjective_factorization {S Op R : Type}
    (act : Op → S → S) (D : Demand S)
    (q : S → R) (hsurj : ∀ r : R, ∃ a : S, q a = r) (hsound : Sound act D q) :
    ∃ h : R → Q act D,
      (∀ a : S, h (q a) = piQ act D a) ∧
      ∀ h' : R → Q act D, (∀ a : S, h' (q a) = piQ act D a) → h' = h := by
  let h : R → Q act D := fun r => piQ act D (Classical.choose (hsurj r))
  have hh : ∀ a : S, h (q a) = piQ act D a := by
    intro a
    have hspec : q (Classical.choose (hsurj (q a))) = q a :=
      Classical.choose_spec (hsurj (q a))
    exact Quotient.sound (hsound _ a hspec)
  refine ⟨h, hh, ?_⟩
  intro h' hh'
  funext r
  obtain ⟨a, ha⟩ := hsurj r
  calc h' r = h' (q a) := by rw [← ha]
    _ = piQ act D a := hh' a
    _ = h (q a) := (hh a).symm
    _ = h r := by rw [ha]

end Aleph.IR
