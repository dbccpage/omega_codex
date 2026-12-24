import Init

/-!
# Forgetting which pair witnessed a difference

Each report names three occurrences. A two-pole readout makes the report
true when the three readings are not all equal. A marked report keeps one
bit selecting a specific difference from the first port. All occurrences
are shared by name across reports.

`forget_marks` characterizes the erasure for any family of reports.
The six explicitly listed reports below form a Fano plane with one line
removed. `replace_in_context` computes their effect on any further
condition that sees only their three boundary ports. `extension_count`
computes the multiplicity lost by this replacement.

Lean 4.33.0, core only. From the directory containing the file, run
`lean WitnessedDifferenceErasure.lean`.
-/

namespace WitnessedDifferenceErasure

structure Report (α : Type) where
  anchor : α
  left : α
  right : α

def Mixed (readout : α → Bool) (row : Report α) : Prop :=
  readout row.anchor ≠ readout row.left ∨ readout row.anchor ≠ readout row.right

def Marked (readout : α → Bool) (row : Report α) (selectRight : Bool) : Prop :=
  if selectRight then readout row.anchor ≠ readout row.right else readout row.anchor ≠ readout row.left

private theorem choose_mark (a b c : Bool) :
    (a ≠ b ∨ a ≠ c) → (if a == b then a ≠ c else a ≠ b) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem drop_mark (a b c selectRight : Bool) :
    (if selectRight then a ≠ c else a ≠ b) → (a ≠ b ∨ a ≠ c) := by
  cases selectRight
  · exact Or.inl
  · exact Or.inr

theorem forget_marks {α : Type} {n : Nat} (rows : Fin n → Report α) :
    (∃ readout : α → Bool, ∀ i, Mixed readout (rows i)) ↔
      ∃ mark : Fin n → Bool, ∃ readout : α → Bool, ∀ i, Marked readout (rows i) (mark i) := by
  constructor
  · intro ⟨readout, mixed⟩
    let mark (i : Fin n) := readout (rows i).anchor == readout (rows i).left
    refine ⟨mark, readout, ?_⟩
    intro i
    exact choose_mark _ _ _ (mixed i)
  · intro ⟨mark, readout, h⟩
    refine ⟨readout, ?_⟩
    intro i
    exact drop_mark _ _ _ (mark i) (h i)

def mixedBit (a b c : Bool) : Bool := (a != b) || (a != c)

theorem mixedBit_iff (readout : α → Bool) (r : Report α) :
    mixedBit (readout r.anchor) (readout r.left) (readout r.right) = true ↔ Mixed readout r := by
  unfold mixedBit Mixed
  cases readout r.anchor <;> cases readout r.left <;> cases readout r.right <;> decide

-- The three perfect matchings of four interior ports supply two reports each.
def six (a b c u v w z : Bool) : Bool :=
  mixedBit a u v && mixedBit a w z &&
  mixedBit b u w && mixedBit b v z &&
  mixedBit c u z && mixedBit c v w

theorem six_forces_agreement (a b c u v w z : Bool) :
    six a b c u v w z = true → a = b ∧ b = c := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> cases z <;> decide

theorem six_realizes_agreement (a : Bool) :
    six a a a (!a) (!a) (!a) (!a) = true := by
  cases a <;> decide

theorem boundary_iff (a b c : Bool) :
    (∃ u v w z : Bool, six a b c u v w z = true) ↔ a = b ∧ b = c := by
  constructor
  · intro ⟨u, v, w, z, h⟩
    exact six_forces_agreement a b c u v w z h
  · intro ⟨rfl, rfl⟩
    exact ⟨_, _, _, _, six_realizes_agreement _⟩

theorem replace_in_context (outside : Bool → Bool → Bool → Prop) (a b c : Bool) :
    (∃ u v w z : Bool, outside a b c ∧ six a b c u v w z = true) ↔
      outside a b c ∧ a = b ∧ b = c := by
  constructor
  · intro ⟨u, v, w, z, h, yes⟩
    exact ⟨h, (boundary_iff a b c).mp ⟨u, v, w, z, yes⟩⟩
  · intro ⟨h, same⟩
    obtain ⟨u, v, w, z, yes⟩ := (boundary_iff a b c).mpr same
    exact ⟨u, v, w, z, h, yes⟩

theorem seven_impossible (a b c u v w z : Bool) :
    ¬ (six a b c u v w z = true ∧ mixedBit a b c = true) := by
  intro ⟨h, mixed⟩
  obtain ⟨rfl, rfl⟩ := six_forces_agreement _ _ _ _ _ _ _ h
  cases a <;> contradiction

def extensionCount (a b c : Bool) : Nat :=
  let bits := [false, true]
  let values := bits.flatMap fun u => bits.flatMap fun v =>
    bits.flatMap fun w => bits.map fun z => six a b c u v w z
  (values.filter id).length

theorem extension_count (a b c : Bool) :
    extensionCount a b c = (if a = b ∧ b = c then 5 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

#print axioms forget_marks
#print axioms replace_in_context
#print axioms seven_impossible
#print axioms extension_count

end WitnessedDifferenceErasure
