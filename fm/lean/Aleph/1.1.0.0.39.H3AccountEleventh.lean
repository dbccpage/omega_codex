/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3AccountEleventh.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Eleventh seed: a writing can collide on one relation only

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/eleventh/paper.md`, `lean4/Eleventh/Compare.lean`
(`r_collision_not_s` via `twoBetween_not_determines_r` and `twoBetween_determines_s`
in `lean4/Eleventh/Step.lean`, `writing_not_identify`, `labeled_cost_is_size`),
`lean4/Eleventh/State.lean` (`twoBetween`).

Task: decide whether one writing of two terms determines each relation.
Comparison class: writings of the two terms, against identification, which drops a term.
Cost measure: the labeled size, which is the underlying size. The writing is not an extra assertion.
A writing that sends both terms to one image collides on `r` when `0 r 1` is asserted
and determines `s` when `s` asserts nothing.
Core Lean only. No Mathlib, no proof placeholder, no declared postulate.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3AccountEleventh

/-- `m = 0` means the relation asserts nothing, so every writing determines it.
    Otherwise the two images must differ. -/
def determines (m w0 w1 : Nat) : Prop := m = 0 ∨ w0 ≠ w1

theorem r_collision_not_s :
    ¬ determines 1 0 0 ∧ determines 0 0 0 := by
  constructor
  · intro h
    rcases h with h | h
    · cases h
    · exact h rfl
  · exact Or.inl rfl

structure Labeled where
  n : Nat
  mult : Nat
  writing : Nat
  deriving DecidableEq, Repr

def Labeled.size (t : Labeled) : Nat := t.n + t.mult

/-- The two-term state with one `r` assertion. The writing keeps both terms. -/
def twoBetween : Labeled := ⟨2, 1, 0⟩

/-- Identification of those two terms. One term remains. -/
def identified : Labeled := ⟨1, 1, 0⟩

theorem labeled_cost_is_size (t : Labeled) : t.size = t.n + t.mult := rfl

theorem writing_not_identify :
    twoBetween.size = 3 ∧ identified.size = 2 ∧ twoBetween.n = 2 ∧
      identified.n = 1 ∧ twoBetween ≠ identified := by
  decide

end WitnessedDifference.H3AccountEleventh
