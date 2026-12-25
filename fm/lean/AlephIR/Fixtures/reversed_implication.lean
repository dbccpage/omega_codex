-- Adversarial: one direction only. `fwd` has classifier *vocabulary* but is
-- an implication, not an iff. Spec section 2: classify needs both arrows.
-- The reverse direction is false, with a concrete counterexample.
namespace Adv.ReversedImplication

def N (n : Nat) : Nat := n

def E (_x _y : Nat) : Prop := True

theorem fwd (x y : Nat) : N x = N y → E x y := fun _ => trivial

theorem not_classifier : ¬ ∀ x y, N x = N y ↔ E x y := by
  intro h
  have h01 : N 0 = N 1 := (h 0 1).mpr trivial
  exact (by decide : ¬ (0 : Nat) = 1) h01

end Adv.ReversedImplication
