/-!
# PresentationCompletion: Protected queries on a realized presentation
Pure Lean 4 core formalization (0 Mathlib, zero placeholders, 0 Classical.choice)
-/

namespace WitnessedDifference.PresentationCompletion

universe u v w

variable {X : Type u} {P : Type v} {Y : Type w}

/-- The presentation of a source point in the image subtype. -/
def imagePresentation (p : X → P) (x : X) : { s : P // ∃ x', p x' = s } :=
  ⟨p x, ⟨x, rfl⟩⟩

/-- Nearby presented values control nearby protected answers. -/
def RelativeControl (distP : P → P → Int) (distY : Y → Y → Int)
    (p : X → P) (q : X → Y) : Prop :=
  ∀ ε : Int, 0 < ε → ∃ δ : Int, 0 < δ ∧ ∀ x x', distP (p x) (p x') < δ → distY (q x) (q x') < ε

theorem relative_control_fiber_constant [DecidableEq Y]
    {distP : P → P → Int} {distY : Y → Y → Int}
    (distY_pos : ∀ y y', y ≠ y' → 0 < distY y y')
    (distP_self : ∀ pt, distP pt pt = 0)
    (p : X → P) (q : X → Y)
    (h : RelativeControl distP distY p q) {x x' : X} (hp : p x = p x') : q x = q x' := by
  if hq : q x = q x' then
    exact hq
  else
    have hpos := distY_pos (q x) (q x') hq
    obtain ⟨δ, hδ_pos, hδ⟩ := h _ hpos
    have hd : distP (p x) (p x') < δ := by
      rw [hp, distP_self]
      exact hδ_pos
    have hcontr := hδ x x' hd
    exact False.elim (Int.lt_irrefl _ hcontr)

/-- An explicit image witness selector defines an answer map. -/
def imageQuery (p : X → P) (q : X → Y)
    (sel : { s : P // ∃ x', p x' = s } → X)
    (s : { s : P // ∃ x', p x' = s }) : Y :=
  q (sel s)

theorem imageQuery_agrees [DecidableEq Y]
    {distP : P → P → Int} {distY : Y → Y → Int}
    (distY_pos : ∀ y y', y ≠ y' → 0 < distY y y')
    (distP_self : ∀ pt, distP pt pt = 0)
    (p : X → P) (q : X → Y)
    (sel : { s : P // ∃ x', p x' = s } → X)
    (hsel : ∀ s, p (sel s) = s.val)
    (h : RelativeControl distP distY p q) (x : X) :
    imageQuery p q sel (imagePresentation p x) = q x := by
  apply relative_control_fiber_constant distY_pos distP_self p q h
  exact hsel (imagePresentation p x)

end WitnessedDifference.PresentationCompletion
