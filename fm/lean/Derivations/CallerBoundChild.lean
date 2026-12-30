import GradeTwo.RecoveredContracts

namespace GradeTwo.CallerBoundChild
open GradeTwo.RecoveredContracts

/-- A decoded packet/receipt pair. The parent is the complete problem value
    read from the packet. The identifiers label the packet and receipt. -/
structure Child (Problem : Type) where
  parent : Problem
  packetId : Nat
  receiptId : Nat

variable {P : Type} [DecidableEq P]

/-- The supplied replay checks acceptance and independent validation of this
    particular pair. Equality with the actual caller is checked separately. -/
def accepts (caller : P) (replay : Child P → Bool) (c : Child P) : Bool :=
  replay c && decide (c.parent = caller)

theorem accepts_iff (caller : P) (replay : Child P → Bool) (c : Child P) :
    accepts caller replay c = true ↔ replay c = true ∧ c.parent = caller := by
  simp [accepts]

theorem foreign_refused (caller : P) (replay : Child P → Bool) (c : Child P)
    (foreign : c.parent ≠ caller) : accepts caller replay c = false := by
  simp [accepts, foreign]

/-- The source retains the first occurrence of each accepted packet. At this
    boundary the input lists distinct packets in source order. -/
def receiptIds (caller : P) (replay : Child P → Bool) (children : List (Child P)) : List Nat :=
  (children.filter (accepts caller replay)).map Child.receiptId

theorem mem_receipt_ids_iff (caller : P) (replay : Child P → Bool)
    (children : List (Child P)) (id : Nat) :
    id ∈ receiptIds caller replay children ↔ ∃ c ∈ children,
      replay c = true ∧ c.parent = caller ∧ c.receiptId = id := by
  simp [receiptIds, List.mem_map, List.mem_filter, accepts_iff, and_assoc]

theorem proposal_iff_bound (caller : P) (replay : Child P → Bool) (children : List (Child P))
    (valid agree active sameComplete cecComplete : Bool) (repairs output : List Nat) :
    terminal valid agree active repairs (receiptIds caller replay children) sameComplete cecComplete =
        .proposal output ↔
      valid = true ∧ agree = true ∧ active = true ∧ repairs = [] ∧
      (∃ c ∈ children, replay c = true ∧ c.parent = caller) ∧
      sameComplete = true ∧ receiptIds caller replay children = output := by
  rw [proposal_iff]
  have nonempty : receiptIds caller replay children ≠ [] ↔
      ∃ c ∈ children, replay c = true ∧ c.parent = caller := by
    constructor
    · intro h
      obtain ⟨id, hi⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨c, hc, hr, hp, _⟩ := (mem_receipt_ids_iff caller replay children id).mp hi
      exact ⟨c, hc, hr, hp⟩
    · rintro ⟨c, hc, hr, hp⟩ empty
      have mem := (mem_receipt_ids_iff caller replay children c.receiptId).mpr ⟨c, hc, hr, hp, rfl⟩
      simp [empty] at mem
  rw [nonempty]

end GradeTwo.CallerBoundChild
