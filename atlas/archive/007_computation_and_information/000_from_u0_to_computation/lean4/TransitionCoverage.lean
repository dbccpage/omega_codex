set_option autoImplicit false

namespace TransitionCoverage

inductive Config (Extra : Type) where
  | left | right | mixed | extra (value : Extra)
  deriving DecidableEq

def exchange {E : Type} (flip : E → E) : Config E → Config E
  | .left => .right
  | .right => .left
  | .mixed => .mixed
  | .extra e => .extra (flip e)

def reset {E : Type} (_ : Config E) : Config E := .mixed

def resetPoles {E : Type} : Config E → Config E
  | .extra e => .extra e
  | _ => .mixed

def commutes {E : Type} (flip : E → E) (step : Config E → Config E) : Prop :=
  ∀ x, step (exchange flip x) = exchange flip (step x)

def injective {C : Type} (f : C → C) : Prop := ∀ x y, f x = f y → x = y

theorem exchange_involutive {E : Type} (flip : E → E) (h : ∀ e, flip (flip e) = e) :
    ∀ x, exchange flip (exchange flip x) = x := by
  intro x
  cases x <;> simp [exchange, h]

theorem local_resets {E : Type} (flip : E → E) :
    commutes flip reset ∧ commutes flip resetPoles ∧
    ¬ injective (@reset E) ∧ ¬ injective (@resetPoles E) ∧
    (∀ x : Config E, reset (reset x) = reset x) ∧
    (∀ x : Config E, resetPoles (resetPoles x) = resetPoles x) ∧
    (∀ x : Config E, x = .left ∨ x = .right ∨ x = .mixed → reset x = resetPoles x) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_, fun _ => rfl, ?_, ?_⟩
  · intro x
    cases x <;> rfl
  · intro h
    cases h .left .right rfl
  · intro h
    cases h .left .right rfl
  · intro x
    cases x <;> rfl
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> rfl

private theorem mixed_unique {E : Type} (empty : E → False)
    (flip : E → E) (y : Config E) (h : y = exchange flip y) : y = .mixed := by
  cases y with
  | left | right => cases h
  | mixed => rfl
  | extra e => exact (empty e).elim

private theorem covered_classification {E : Type} (empty : E → False)
    (flip : E → E) (f : Config E → Config E) (eqv : commutes flip f) :
    (∀ x, f x = x) ∨ (∀ x, f x = exchange flip x) ∨ (∀ x, f x = reset x) := by
  have hm := mixed_unique empty flip (f .mixed) (eqv .mixed)
  have hr : f .right = exchange flip (f .left) := eqv .left
  cases hl : f .left with
  | left =>
    left
    intro x
    cases x with
    | left => exact hl
    | right => simpa only [hl, exchange] using hr
    | mixed => exact hm
    | extra e => exact (empty e).elim
  | right =>
    right; left
    intro x
    cases x with
    | left => exact hl
    | right => simpa only [hl, exchange] using hr
    | mixed => exact hm
    | extra e => exact (empty e).elim
  | mixed =>
    right; right
    intro x
    cases x with
    | left => exact hl
    | right => simpa only [hl, exchange, reset] using hr
    | mixed => exact hm
    | extra e => exact (empty e).elim
  | extra e => exact (empty e).elim

theorem unique_reset_iff_coverage {E : Type} (flip : E → E) (inv : ∀ e, flip (flip e) = e) :
    (∀ f : Config E → Config E, commutes flip f → ¬ injective f →
      ∀ x, f x = reset x) ↔ (E → False) := by
  constructor
  · intro unique e
    have laws := local_resets flip
    cases unique resetPoles laws.2.1 laws.2.2.2.1 (.extra e)
  · intro empty f eqv ni
    rcases covered_classification empty flip f eqv with hid | hex | hr
    · exact (ni (fun x y h => (hid x).symm.trans (h.trans (hid y)))).elim
    · apply False.elim
      apply ni
      intro x y h
      rw [hex x, hex y] at h
      have t := congrArg (exchange flip) h
      rwa [exchange_involutive flip inv x, exchange_involutive flip inv y] at t
    · exact hr

end TransitionCoverage
