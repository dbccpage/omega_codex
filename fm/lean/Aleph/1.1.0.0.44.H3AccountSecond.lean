/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3AccountSecond.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Second seed: one rename moves the arb edge, and the second rename returns it

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `lean4/Second/Rename.lean`, `lean4/Second/Cost.lean`, `lean4/Second/Carry.lean`,
`paper/second/paper.md`.

Task: the converse direction on a single directed edge. One swap does not fix the edge.
The same swap, applied again, returns it.
Comparison class: the names `0` and `1`, and the arb edge `(0, 1)`.
Cost measure: the number of renames. One rename is not a return. Two renames are.
The bound-3 pair search is not this one-edge converse.
Core Lean only. Mathlib stays out. Each proof is closed.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3AccountSecond

structure Edge where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

def swap01 (x : Nat) : Nat :=
  if x = 0 then 1 else if x = 1 then 0 else x

def image (f : Nat → Nat) (e : Edge) : Edge := ⟨f e.x, f e.y⟩

def arb : Edge := ⟨0, 1⟩

theorem swap_moves : image swap01 arb = ⟨1, 0⟩ := by
  simp [image, swap01, arb]

theorem one_rename_does_not_return : image swap01 arb ≠ arb := by
  simp [image, swap01, arb]

theorem two_renames_return : image swap01 (image swap01 arb) = arb := by
  simp [image, swap01, arb]

/-- Carrying this edge back to itself takes two renames, not one. -/
theorem carrying_converse :
    image swap01 arb ≠ arb ∧ image swap01 (image swap01 arb) = arb :=
  ⟨one_rename_does_not_return, two_renames_return⟩

end WitnessedDifference.H3AccountSecond
