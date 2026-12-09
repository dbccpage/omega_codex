/-
Driver A certificates (specs/SPEC_reasoning_upgrade.md §4), on this package's
own types.

The retained tie set is a list of class indices supplied by Layer 1. A policy
proposes indices; `selectChecked` keeps only retained ones — contract A2: a
fabricated branch is dropped, never applied. A branch record is a declared
choice at REPRESENTATION grade, so by `Grades.supports` it cannot back a
DERIVATION-grade claim — contract A3. Recording a choice is metatheoretic and
changes no regime. None of this models Python `branch.py` bit-for-bit, and none
of it is about the sealed `Derivation` package.
-/
import AlphaEngine.Grades
import AlphaEngine.Kernel

namespace AlphaEngine.Branch
open AlphaEngine.Grades

/-- A2: only retained indices survive selection. -/
def selectChecked (policy : List Nat → List Nat) (ties : List Nat) : List Nat :=
  (policy ties).filter (fun i => decide (i ∈ ties))

theorem selected_sub_ties (policy : List Nat → List Nat) (ties : List Nat) :
    ∀ i ∈ selectChecked policy ties, i ∈ ties := by
  intro i hi
  unfold selectChecked at hi
  exact of_decide_eq_true (List.mem_filter.mp hi).2

/-- A fabricated index (not retained) is never selected. -/
theorem fabricated_never_selected (policy : List Nat → List Nat) (ties : List Nat)
    (i : Nat) (h : i ∉ ties) : i ∉ selectChecked policy ties :=
  fun hi => h (selected_sub_ties policy ties i hi)

/-- A branch record: the selected classes and the grade it is emitted at. -/
structure BranchRecord where
  selected : List Nat
  grade : Grade

/-- Records are emitted at REPRESENTATION — a declared choice. -/
def mkBranchRecord (selected : List Nat) : BranchRecord :=
  ⟨selected, .representation⟩

theorem branch_record_grade (s : List Nat) :
    (mkBranchRecord s).grade = .representation := rfl

/-- A3: a declared choice cannot support a DERIVATION-grade claim. -/
theorem branch_cannot_support_derivation (s : List Nat) :
    supports (mkBranchRecord s).grade .derivation = false := rfl

/-- Recording a choice is metatheoretic: identity on the regime. -/
def recordChoice (r : Kernel.Regime) (_rec : BranchRecord) : Kernel.Regime := r

theorem recordChoice_leaves_regime (r : Kernel.Regime) (rec : BranchRecord) :
    recordChoice r rec = r := rfl

end AlphaEngine.Branch
