namespace Swarm

def SameReport {X R : Type} (report : X → R) (x y : X) : Prop :=
  report x = report y

theorem quotient_factorization_iff
    {X R Y : Type} (report : X → R) (readout : X → Y) :
    (∃ f : Quot (SameReport report) → Y,
      ∀ x, f (Quot.mk (SameReport report) x) = readout x) ↔
      (∀ x y, report x = report y → readout x = readout y) := by
  constructor
  · intro ⟨f, hf⟩ x y h
    calc
      readout x = f (Quot.mk (SameReport report) x) := (hf x).symm
      _ = f (Quot.mk (SameReport report) y) :=
        congrArg f (Quot.sound (show SameReport report x y from h))
      _ = readout y := hf y
  · intro constantOnFibers
    exact ⟨Quot.lift readout constantOnFibers, fun _ => rfl⟩

theorem collision_blocks_factorization
    {X R Y : Type} (report : X → R) (readout : X → Y)
    (x y : X) (same : report x = report y) (different : readout x ≠ readout y) :
    ¬ ∃ f : R → Y, ∀ z, f (report z) = readout z := by
  intro ⟨f, hf⟩
  exact different ((hf x).symm.trans ((congrArg f same).trans (hf y)))

def triangle (a b c : Bool) : Prop := a = b ∧ b = c ∧ a ≠ c

theorem triangle_empty (a b c : Bool) : ¬ triangle a b c := by
  intro ⟨hab, hbc, hac⟩
  exact hac (hab.trans hbc)

theorem triangle_positive (a b c : Bool) :
    (a = b ∧ b = c ∧ a = c) ↔
    (a = false ∧ b = false ∧ c = false) ∨
    (a = true ∧ b = true ∧ c = true) := by
  cases a <;> cases b <;> cases c <;> decide

end Swarm

#print axioms Swarm.quotient_factorization_iff
#print axioms Swarm.collision_blocks_factorization
#print axioms Swarm.triangle_empty
#print axioms Swarm.triangle_positive
