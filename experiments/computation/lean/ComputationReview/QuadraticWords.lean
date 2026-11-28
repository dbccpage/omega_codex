import Std

namespace ComputationReview.QuadraticWords

/-- Low coefficient followed by high coefficient in the basis 1, X. -/
abbrev Word := Bool × Bool

def zero : Word := (false, false)
def one : Word := (true, false)
def x : Word := (false, true)

/-- Multiplication with X² reduced to g₀ + g₁ X in characteristic two. -/
def mul (g a b : Word) : Word :=
  let square := a.2 && b.2
  (xor (a.1 && b.1) (square && g.1),
   xor (xor (a.1 && b.2) (a.2 && b.1)) (square && g.2))

def allNonzeroHaveInverse (g : Word) : Prop :=
  ∀ a : Word, a ≠ zero → ∃ b : Word, mul g a b = one

private theorem unit_at_irreducible : allNonzeroHaveInverse (true, true) := by
  rintro ⟨a, b⟩ h
  cases a <;> cases b
  · exact False.elim (h rfl)
  · exact ⟨(true, true), rfl⟩
  · exact ⟨one, rfl⟩
  · exact ⟨x, rfl⟩

theorem all_nonzero_have_inverse_iff (g : Word) :
    allNonzeroHaveInverse g ↔ g = (true, true) := by
  constructor
  · rcases g with ⟨lo, hi⟩
    intro h
    cases lo
    · obtain ⟨⟨a, b⟩, eq⟩ := h x (by decide)
      cases hi <;> cases a <;> cases b <;> cases eq
    · cases hi
      · obtain ⟨⟨a, b⟩, eq⟩ := h (true, true) (by decide)
        cases a <;> cases b <;> cases eq
      · rfl
  · rintro rfl
    exact unit_at_irreducible

theorem same_bits_different_square :
    mul (false, false) x x = zero ∧ mul (true, true) x x = (true, true) :=
  ⟨rfl, rfl⟩

def add (a b : Word) : Word := (xor a.1 b.1, xor a.2 b.2)

/-- Reports of the affine map at the two public inputs 0 and X. -/
def pairReport (g slope offset : Word) : Word × Word :=
  (offset, add (mul g slope x) offset)

theorem field_pair_recovers_slope (slope offset : Word) :
    let reports := pairReport (true, true) slope offset
    mul (true, true) (add reports.1 reports.2) (true, true) = slope := by
  rcases slope with ⟨a, b⟩
  rcases offset with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem reducible_pair_collision (offset : Word) :
    zero ≠ x ∧ pairReport zero zero offset = pairReport zero x offset :=
  ⟨by decide, rfl⟩

end ComputationReview.QuadraticWords
