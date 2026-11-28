namespace ComputationReview.BoundaryCounts

abbrev Table := Bool → Bool → Bool → Nat

def sumBit (f : Bool → Nat) := f false + f true

def contract (left right : Table) : Nat :=
  sumBit fun a => sumBit fun b => sumBit fun d => left a b d * right a b d

def pin (a b d : Bool) : Table := fun x y z =>
  if (x, y, z) = (a, b, d) then 1 else 0

theorem pin_reads_entry (left : Table) (a b d : Bool) :
    contract left (pin a b d) = left a b d := by
  cases a <;> cases b <;> cases d <;> simp [contract, sumBit, pin]

theorem all_continuations (left other : Table) :
    (∀ right, contract left right = contract other right) ↔ left = other := by
  constructor
  · intro h
    funext a b d
    simpa only [pin_reads_entry] using h (pin a b d)
  · intro h
    rw [h]
    intro right
    rfl

def indicator (p : Bool) : Nat := if p then 1 else 0

def inside (restricted : Bool) : Table := fun a b d =>
  sumBit fun c => indicator ((a || b || !c) && (!a || c || d) &&
    (!restricted || (c == a)))

def outside : Table := fun a b d =>
  sumBit fun e => sumBit fun f => sumBit fun g =>
    indicator ((a || e || !f) && (!b || !e || g) && (!d || f || !g))

def support (t : Table) : Table := fun a b d => if t a b d = 0 then 0 else 1

theorem same_support : support (inside false) = support (inside true) := by
  funext a b d
  cases a <;> cases b <;> cases d <;> decide

theorem figure_counts :
    contract (inside false) outside = 56 ∧ contract (inside true) outside = 40 := by
  decide

theorem no_decoder :
    ¬ ∃ decode : Table → Nat,
      ∀ restricted, decode (support (inside restricted)) = contract (inside restricted) outside := by
  rintro ⟨decode, h⟩
  have h0 := h false
  rw [same_support, figure_counts.1, h true, figure_counts.2] at h0
  contradiction

end ComputationReview.BoundaryCounts
