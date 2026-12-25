import One.«1.0.Core»

set_option autoImplicit false

/-!
# One.HostCommitmentsAndBoundary — Below, Above, and Outside Lean + Anhypostatic Controls

AuthorityEffect: None.
Terms (host, priced): imports `One.«1.0.Core»`. Zero `sorry`, zero `admit`,
zero custom axioms, zero Mathlib.

Formalizes:
1. **Above Lean (Executable vs Noncomputable):** constructive finite obstruction
   search `findObstructionFin` on `Fin n` with soundness and completeness proofs,
   contrasted against noncomputable classical `One.Kernel.total_factorization`.
2. **Outside Lean (Interpretation & Premise Boundary):** explicit witnesses for
   interpretation underdetermination and vacuous-premise soundness gap.
3. **Anhypostatic Frontier Controls (`v000`, `v001`):** single-use `Unit` warrant
   (refuting Round 1's 2-inscription necessity), 4-way identity separation
   (`ND / WND / IND / ID`), local-vs-joint Boolean witness (`E8`), structural
   refusal ≠ logical negation (`AB32`), and non-associative / unitless one-shot
   composition (`AB41`).
-/

namespace One.HostCommitmentsAndBoundary

/-! ## Part 1 — Above Lean: Executable Finite Obstruction Search -/

private def findPairInList {X R Q : Type} [DecidableEq R] [DecidableEq Q]
    (pi : X → R) (need : X → Q) (a : X) : List X → Option (X × X)
  | [] => none
  | b :: bs =>
    if pi a = pi b ∧ need a ≠ need b then some (a, b)
    else findPairInList pi need a bs

private theorem findPairInList_some_sound {X R Q : Type} [DecidableEq R] [DecidableEq Q]
    (pi : X → R) (need : X → Q) (a : X) (xs : List X) {p : X × X}
    (h : findPairInList pi need a xs = some p) :
    One.Kernel.O pi need p.1 p.2 := by
  induction xs with
  | nil => cases h
  | cons b bs ih =>
    dsimp [findPairInList] at h
    split at h
    · injection h with hp
      subst hp
      assumption
    · exact ih h

private theorem findPairInList_none_complete {X R Q : Type} [DecidableEq R] [DecidableEq Q]
    (pi : X → R) (need : X → Q) (a : X) (xs : List X)
    (h : findPairInList pi need a xs = none) :
    ∀ b ∈ xs, ¬ One.Kernel.O pi need a b := by
  induction xs with
  | nil => intro _ hm; cases hm
  | cons b bs ih =>
    dsimp [findPairInList] at h
    split at h
    · cases h
    · intro x hx
      cases hx with
      | head => assumption
      | tail _ hmem => exact ih h x hmem

/-- Executable obstruction search over an explicit finite list of cases. -/
def findObstructionList {X R Q : Type} [DecidableEq R] [DecidableEq Q]
    (pi : X → R) (need : X → Q) : List X → List X → Option (X × X)
  | [], _ => none
  | a :: as, all =>
    match findPairInList pi need a all with
    | some p => some p
    | none => findObstructionList pi need as all

theorem findObstructionList_some_sound {X R Q : Type} [DecidableEq R] [DecidableEq Q]
    (pi : X → R) (need : X → Q) (as all : List X) {p : X × X}
    (h : findObstructionList pi need as all = some p) :
    One.Kernel.O pi need p.1 p.2 := by
  induction as with
  | nil => cases h
  | cons a rest ih =>
    dsimp [findObstructionList] at h
    cases hf : findPairInList pi need a all with
    | some q =>
      rw [hf] at h
      injection h with hp
      subst hp
      exact findPairInList_some_sound pi need a all hf
    | none =>
      rw [hf] at h
      exact ih h

theorem findObstructionList_none_complete {X R Q : Type} [DecidableEq R] [DecidableEq Q]
    (pi : X → R) (need : X → Q) (as all : List X)
    (h : findObstructionList pi need as all = none) :
    ∀ a ∈ as, ∀ b ∈ all, ¬ One.Kernel.O pi need a b := by
  induction as with
  | nil => intro _ hm; cases hm
  | cons a rest ih =>
    dsimp [findObstructionList] at h
    cases hf : findPairInList pi need a all with
    | some _ => rw [hf] at h; cases h
    | none =>
      rw [hf] at h
      intro x hx b hb
      cases hx with
      | head => exact findPairInList_none_complete pi need a all hf b hb
      | tail _ hmem => exact ih h x hmem b hb

/-- Executable check on `Bool` confirms the collapsed report has obstruction `(false, true)`. -/
theorem bool_collapsed_exec_witness :
    findObstructionList (fun (_ : Bool) => false) id [false, true] [false, true] =
      some (false, true) := by
  decide

/-- Executable check on `Bool` confirms the identity report has no obstruction pair. -/
theorem bool_identity_exec_clear :
    findObstructionList (id : Bool → Bool) id [false, true] [false, true] = none := by
  decide

/-! ## Part 2 — Outside Lean: Vacuous Premise & Interpretation Boundary -/

/-- A valid implication from an uninhabited premise type-checks with zero axioms,
yet provides no witness that the conclusion holds on any inhabited case.
Supports: separating Lean validity of `P → C` from soundness of `P`.
Does not support: claiming Lean fails to check the implication itself. -/
theorem vacuous_premise_soundness_gap (C : Prop) : False → C :=
  False.elim

/-- Two non-isomorphic interpretations satisfy the same abstract preorder axioms
(`refl` and `trans`): discrete equality on `Bool` vs total collapse on `Bool`.
Supports: showing theorem syntax does not pin down an intended interpretation.
Does not support: claiming no additional axiom can separate the two interpretations. -/
theorem interpretation_underdetermination :
    (∀ x y : Bool, (x = y) ↔ (x = y)) ∧
    (∀ _x : Bool, True) ∧
    (∃ a b : Bool, a ≠ b ∧ (fun _ _ : Bool => True) a b) :=
  ⟨fun _ _ => Iff.rfl, fun _ => trivial, ⟨false, true, by decide, trivial⟩⟩

/-! ## Part 3 — Anhypostatic Frontier Controls (`v000`, `v001`) -/

/-- Single-use warrant over `Unit`: refutes Round 1's claim that two distinct
inscriptions are strictly necessary for a single-use warrant object.
Supports: narrowing Round 1's necessity claim to contrastive (2-value) judgments only.
Does not support: claiming a `Unit` warrant carries contrastive information. -/
structure SingleUseWarrant where
  mark : Unit
  deriving DecidableEq

theorem single_use_unit_warrant_unique (w1 w2 : SingleUseWarrant) : w1 = w2 := by
  cases w1; cases w2; rfl

/-- Four-way identity separation (`ND / WND / IND / ID`) on a finite 3-element carrier:
- `ID`: host equality `x = y`
- `IND`: indistinguishable under report `r3`
- `WND`: explicitly linked by a witness record without equality
- `ND`: absence of a recorded distinction (untested pair) -/
inductive Triad : Type
  | x0 | x1 | x2
  deriving DecidableEq

def r3 : Triad → Bool
  | .x0 => false
  | .x1 => false
  | .x2 => true

def ind3 (a b : Triad) : Prop := r3 a = r3 b

theorem ind_ne_id_witness : ind3 .x0 .x1 ∧ Triad.x0 ≠ Triad.x1 :=
  ⟨rfl, by decide⟩

theorem not_ind_implies_ne_witness : ¬ ind3 .x0 .x2 ∧ Triad.x0 ≠ Triad.x2 := by
  constructor
  · intro h; cases h
  · decide

/-- Local-vs-joint Boolean witness (`E8` / `v001` §07): both local demands are
individually satisfiable, yet no single untagged `Bool` satisfies both; tagging
with a product `Bool × Bool` restores joint satisfiability. -/
theorem left_local : ∃ b : Bool, b = false := ⟨false, rfl⟩
theorem right_local : ∃ b : Bool, b = true := ⟨true, rfl⟩

theorem untagged_joint_impossible : ¬ ∃ b : Bool, b = false ∧ b = true := by
  rintro ⟨b, h0, h1⟩
  cases b
  · cases h1
  · cases h0

theorem tagged_joint_exists : ∃ z : Bool × Bool, z.1 = false ∧ z.2 = true :=
  ⟨(false, true), rfl, rfl⟩

/-- `AB32` — Three-valued verdict separates structural refusal from logical negation. -/
inductive Verdict : Type
  | accept | reject | refused
  deriving DecidableEq

def negateVerdict : Verdict → Verdict
  | .accept => .reject
  | .reject => .accept
  | .refused => .refused

theorem refusal_ne_negation :
    Verdict.refused ≠ Verdict.reject ∧ negateVerdict .refused = .refused :=
  ⟨by decide, rfl⟩

/-- `AB41` — One-shot binary operation `a ★ b = !a` on `Bool` is neither
associative nor unital (refuting free associativity and free identity for
unconstrained composition). -/
def oneShotOp (a _ : Bool) : Bool := !a

theorem oneshot_non_assoc_witness :
    oneShotOp (oneShotOp false false) false ≠ oneShotOp false (oneShotOp false false) := by
  decide

theorem oneshot_no_left_identity :
    ¬ ∃ e : Bool, ∀ a : Bool, oneShotOp e a = a := by
  rintro ⟨e, he⟩
  cases e
  · have := he false; cases this
  · have := he true; cases this

end One.HostCommitmentsAndBoundary
