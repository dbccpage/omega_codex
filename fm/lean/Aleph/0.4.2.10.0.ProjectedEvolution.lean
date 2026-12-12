/-!
# Projection of a discrete evolution

Terms: the evolution composes on the ambient carrier, and the observation
is a retraction onto the observed carrier. Composition holds at a given state
and pair of times precisely when the final report agrees with and without
re-embedding the intermediate report.

AuthorityEffect: None.
-/

set_option autoImplicit false

namespace Aleph.ProjectedEvolution

universe u v w

def projected {X : Type u} {Y : Type v} {Time : Type w}
    (evolve : Time → X → X) (embed : Y → X) (report : X → Y) (t : Time) (y : Y) : Y :=
  report (evolve t (embed y))

theorem composition_iff {X : Type u} {Y : Type v} {Time : Type w} [Add Time]
    (evolve : Time → X → X) (embed : Y → X) (report : X → Y)
    (additive : ∀ s t x, evolve (s + t) x = evolve s (evolve t x))
    (s t : Time) (y : Y) :
    projected evolve embed report (s + t) y =
      projected evolve embed report s (projected evolve embed report t y) ↔
    report (evolve s (evolve t (embed y))) =
      report (evolve s (embed (report (evolve t (embed y))))) := by
  simp only [projected, additive]

def swapStep : Nat → Bool × Bool → Bool × Bool
  | 0, x => x
  | t + 1, x => Prod.swap (swapStep t x)

theorem swapStep_add (s t : Nat) (x : Bool × Bool) :
    swapStep (s + t) x = swapStep s (swapStep t x) := by
  induction s with
  | zero => simp [swapStep]
  | succ s ih => rw [Nat.succ_add, swapStep, swapStep, ih]

def firstAxis (b : Bool) : Bool × Bool := (b, false)

theorem firstAxis_section (b : Bool) : (firstAxis b).1 = b := rfl

theorem projected_swap_fails_composition :
    projected swapStep firstAxis Prod.fst (1 + 1) true ≠
      projected swapStep firstAxis Prod.fst 1
        (projected swapStep firstAxis Prod.fst 1 true) := by
  decide

/-- A linear shear on rational states with additive rational time. -/
def shear (t : Rat) (x : Rat × Rat) : Rat × Rat :=
  (x.1 + t * x.2, x.2)

theorem shear_add (s t : Rat) (x : Rat × Rat) :
    shear (s + t) x = shear s (shear t x) := by
  simp only [shear, Rat.add_mul, Prod.mk.injEq, and_true]
  rw [Rat.add_assoc, Rat.add_comm (s * x.2) (t * x.2), ← Rat.add_assoc]

def diagonal (x : Rat) : Rat × Rat := (x, x)

theorem diagonal_section (x : Rat) : (diagonal x).1 = x := rfl

theorem projected_shear_fails_composition :
    projected shear diagonal Prod.fst (1 + 1) 1 ≠
      projected shear diagonal Prod.fst 1 (projected shear diagonal Prod.fst 1 1) := by
  simp [projected, shear, diagonal]
  decide +kernel

end Aleph.ProjectedEvolution
