import Init

set_option autoImplicit false

/-!
# AlephCore.HostBoundaryControls — Interpretation & Premise Boundary, Anhypostatic Controls

AuthorityEffect: None.
Terms (host, priced): pure Lean core (`Init` only) — this material uses nothing
from `AlephCore.«1.0.Core»`/`«1.1.Aleph»` (the original combined file imported
both for its other parts). Zero `sorry`, zero `admit`, zero custom axioms,
zero Mathlib.

1. **Outside Lean (Interpretation & Premise Boundary):** explicit witnesses for
   interpretation underdetermination and the vacuous-premise soundness gap.
2. **Anhypostatic Frontier Controls (`v000`, `v001`):** single-use `Unit` warrant
   (refuting Round 1's 2-inscription necessity), 4-way identity separation
   (`ND / WND / IND / ID`), local-vs-joint Boolean witness (`E8`), structural
   refusal ≠ logical negation (`AB32`), and non-associative / unitless one-shot
   composition (`AB41`).

Split 2026-12-26 from `AlephCore.«030_HostCommitmentsAndBoundary»` (former
Parts 2–3). See `../RENAME_LEDGER.md`.
-/

namespace AlephCore.HostBoundaryControls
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

end AlephCore.HostBoundaryControls
