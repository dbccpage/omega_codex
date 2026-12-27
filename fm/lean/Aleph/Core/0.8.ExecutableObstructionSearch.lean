import Aleph.Core.«1.0.Core»

set_option autoImplicit false

/-!
# AlephCore.ExecutableObstructionSearch — Executable Finite Obstruction Search

AuthorityEffect: None.
Terms (host, priced): imports `AlephCore.«1.0.Core»` (the obstruction predicate
`AlephCore.Kernel.O`). Zero `sorry`, zero `admit`, zero custom axioms, zero Mathlib.

Constructive obstruction search `findObstructionList` over explicit finite lists,
with soundness (`findObstructionList_some_sound`) and list-relative completeness
(`findObstructionList_none_complete`) proofs, contrasted against the noncomputable
classical `AlephCore.Kernel.total_factorization` in `1.0.Core`.

Header corrected 2026-12-26: the original header of
`AlephCore.«030_HostCommitmentsAndBoundary»` named a `findObstructionFin` on
`Fin n`; no such declaration exists in this corpus — the search is over explicit
lists. Canonical counterpart: `Aleph.«0.2.3.1.8.FiberDescentClassifier»` in
`fm/lean/Aleph` owns `findObstruction`/`findPartner` over `Aleph.Obstruction.O`
with its own soundness/completeness theorems; this module is the
`AlephCore.Kernel.O` variant with a two-list (candidates × universe) signature.
See `../CLAIMS_AUDIT.md` and `../RENAME_LEDGER.md`.

Split 2026-12-26 from `AlephCore.«030_HostCommitmentsAndBoundary»` (former Part 1).
-/

namespace AlephCore.ExecutableObstructionSearch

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
    AlephCore.Kernel.O pi need p.1 p.2 := by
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
    ∀ b ∈ xs, ¬ AlephCore.Kernel.O pi need a b := by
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
    AlephCore.Kernel.O pi need p.1 p.2 := by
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
    ∀ a ∈ as, ∀ b ∈ all, ¬ AlephCore.Kernel.O pi need a b := by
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

end AlephCore.ExecutableObstructionSearch
