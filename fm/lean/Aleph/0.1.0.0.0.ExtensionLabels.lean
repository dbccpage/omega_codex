/-!
# Aleph.«0.1.0.0.0.ExtensionLabels» — two labels for proposed transitions

AuthorityEffect: None.

Every transition in the Aleph library is labelled by one of two rules:
remove a witnessed obstruction, or add structure. This file fixes the label
type and the facts about the labels alone. Later files tie each label to its
effect on a report.

Terms: Lean core (`inductive`, `DecidableEq`, `List`).

Source: §1 of `AnomalonCosmos/TheAleph/aleph.lean` (`aleph:sec_1`).
-/

namespace Aleph

/-- The two transition labels. -/
inductive Rule where
  | removeObstruction
  | addStructure
  deriving DecidableEq, Repr

namespace Rule

/-- The two labels are distinct. -/
theorem distinct : Rule.removeObstruction ≠ Rule.addStructure := by decide

/-- Every label is one of the two rules. -/
theorem cases_two (r : Rule) : r = .removeObstruction ∨ r = .addStructure := by
  cases r <;> simp

/-- The label listing, in the order the rules are stated. -/
def all : List Rule := [.removeObstruction, .addStructure]

/-- The listing names every label. -/
theorem mem_all (r : Rule) : r ∈ all := by
  cases r <;> simp [all]

/-- The listing has exactly two entries. -/
theorem all_length : all.length = 2 := rfl

/-- The listing has no repeats. -/
theorem all_nodup : all.Nodup := by decide

/-- Whether a list of enacted labels contains a structure step. -/
def addsStructure (rs : List Rule) : Bool := rs.contains .addStructure

/-- The empty step enacts no structure. -/
theorem addsStructure_nil : addsStructure [] = false := rfl

/-- A step that lists `addStructure` adds structure. -/
theorem addsStructure_of_mem {rs : List Rule} (h : Rule.addStructure ∈ rs) :
    addsStructure rs = true := by
  simp [addsStructure, h]

/-- `addsStructure` returns `true` exactly when `Rule.addStructure` occurs in `rs`. -/
theorem addsStructure_iff {rs : List Rule} :
    addsStructure rs = true ↔ Rule.addStructure ∈ rs := by
  simp [addsStructure]

#print axioms distinct
#print axioms cases_two
#print axioms mem_all
#print axioms all_length
#print axioms all_nodup
#print axioms addsStructure_nil
#print axioms addsStructure_of_mem
#print axioms addsStructure_iff

end Rule

end Aleph

