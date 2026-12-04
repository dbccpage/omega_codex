namespace WholeFiberAcceptance

def WholeFiber {X R : Type} (report : X → R) (correct : X → Prop) (r : R) : Prop :=
  ∀ x, report x = r → correct x

theorem whole_fiber_sound {X R : Type} (report : X → R) (correct : X → Prop)
    (x : X) (h : WholeFiber report correct (report x)) : correct x :=
  h x rfl

theorem whole_fiber_maximal {X R : Type} (report : X → R) (correct : X → Prop)
    (accept : R → Prop) (sound : ∀ x, accept (report x) → correct x) :
    ∀ r, accept r → WholeFiber report correct r := by
  intro r accepted x reportEq
  rw [← reportEq] at accepted
  exact sound x accepted

theorem empty_fiber_accepted {X R : Type} (report : X → R) (correct : X → Prop)
    (r : R) (empty : ∀ x, report x ≠ r) : WholeFiber report correct r := by
  intro x reportEq
  exact False.elim (empty x reportEq)

#print axioms whole_fiber_sound
#print axioms whole_fiber_maximal
#print axioms empty_fiber_accepted

end WholeFiberAcceptance
