/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeSecond.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Second discharge: one carrying edge and one swap

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `lean4/Second/Cost.lean`, `lean4/Second/Rename.lean`,
`code/second/reach.py`, `code/second/cost.py`.

Live and not restated here: `WitnessedDifference.H3AccountSecond`
(`carrying_converse`, `two_renames_return`) and the bound-3 pair search
`checks_g10::h3_close_base_second::second_carrying_pair_search_matches_pin`.
The carrying edge is the same arb edge `(0, 1)`. The swap is the function on
`Nat` that exchanges `0` and `1` and fixes every other numeral.
Core Lean only.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeSecond

structure Edge where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

/-- Exchange 0 and 1. Every other numeral stays. -/
def swap01 (x : Nat) : Nat :=
  if x = 0 then 1 else if x = 1 then 0 else x

def image (f : Nat → Nat) (e : Edge) : Edge := ⟨f e.x, f e.y⟩

/-- The arb edge already used by `H3AccountSecond`. -/
def arb : Edge := ⟨0, 1⟩

theorem one_rename_does_not_return : image swap01 arb ≠ arb := by
  decide

theorem two_renames_return : image swap01 (image swap01 arb) = arb := rfl

/-- Converse on this edge: one swap is not a return, and the same swap again is. -/
theorem carrying_converse :
    image swap01 arb ≠ arb ∧ image swap01 (image swap01 arb) = arb :=
  ⟨one_rename_does_not_return, two_renames_return⟩

structure Mini where
  terms : List Nat
  asserts : List (Nat × Nat)
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

def size (s : Mini) : Nat := s.terms.length + s.asserts.length

def rename01 (s : Mini) : Mini where
  terms := s.terms.map swap01
  asserts := s.asserts.map fun p => (swap01 p.1, swap01 p.2)
  a := swap01 s.a
  b := swap01 s.b

/-- Names 0 and 1, terms 0 and 1, the arb assertion. Size 3. -/
def concrete : Mini where
  terms := [0, 1]
  asserts := [(0, 1)]
  a := 0
  b := 1

/-- One step: assert the reverse pair of the two names. -/
def step (s : Mini) : Mini :=
  { s with asserts := (s.b, s.a) :: s.asserts }

/-- The swap leaves the size of this state unchanged. -/
theorem size_unchanged_under_swap : size (rename01 concrete) = size concrete := rfl

/-- The image of this step under the swap is the step of the swapped state. -/
theorem step_image_is_swapped_step :
    rename01 (step concrete) = step (rename01 concrete) := rfl

/-- Lower bound on this one state.
Task: add the reverse assertion on the concrete state with names 0 and 1.
Comparison class: that one step, not every second-seed sequence.
Cost measure: the change count, here 1, beside the size difference.
-/
theorem concrete_size_gap : size (step concrete) = 1 + size concrete := rfl

/-- Size of what is given on this carrier. -/
def givenSize : Nat := size concrete

/-- `0` when the term list still contains the original terms `0` and `1`.
Each missing original term adds one. -/
def destroyed (s : Mini) : Nat :=
  (if s.terms.contains 0 then 0 else 1) + (if s.terms.contains 1 then 0 else 1)

/-- Fewest changes on this one step.
Task: add the reverse assertion on the concrete state with names 0 and 1.
Comparison class: that one step, not every second-seed sequence.
Cost measure: terms plus assertions minus the size of what is given.
-/
theorem fewest_changes_on_step :
    size (step concrete) =
        (step concrete).terms.length + (step concrete).asserts.length ∧
      size (step concrete) = givenSize + 1 ∧
        size (step concrete) - givenSize = 1 ∧
          destroyed concrete = 0 ∧
            destroyed (step concrete) = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Term count. Each term is its own class when two terms joined by an
assertion are not placed in one class. On these two states the count is the
term count. -/
def classes (s : Mini) : Nat := s.terms.length

theorem split_mono_on_step : classes concrete ≤ classes (step concrete) :=
  Nat.le_refl _

/-- The swap keeps the difference from `givenSize`, and both original terms
remain on the renamed term list. -/
theorem rename_keeps_formula :
    size (rename01 concrete) - givenSize = size concrete - givenSize ∧
      destroyed (rename01 concrete) = 0 :=
  ⟨rfl, rfl⟩

end WitnessedDifference.H3DischargeSecond
