/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3AccountThirteenth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Thirteenth seed: under C-C2 the result is the coarser writing

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `research/thirteenth/reading_the_seed.md` (C-C2), `paper/thirteenth/paper.md`,
`lean4/Thirteenth/Compare.lean` (`coarse_extra`, `coarse_cost_descends`,
`no_cross_constraint`).

Task: tell `0 r 1` from `0 s 1` after forgetting which relation was written.
Comparison class: finer two-relation writings of the same pairs, quotiented by the sum of multiplicities.
Cost measure: term count plus the coarser multiplicity. That cost agrees on the two writings.
The two finer results differ, their coarser writings agree, and a collision on one pair
does not force a collision on another pair.
Core Lean only. No Mathlib, no proof placeholder, no declared postulate.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3AccountThirteenth

structure Fine where
  mr : Nat
  ms : Nat
  deriving DecidableEq, Repr

def coarse (s : Fine) : Nat := s.mr + s.ms

def rOnly : Fine := ⟨1, 0⟩
def sOnly : Fine := ⟨0, 1⟩

def sizeOf (terms coarseSum : Nat) : Nat := terms + coarseSum

theorem coarse_extra : rOnly ≠ sOnly ∧ coarse rOnly = coarse sOnly := by decide

theorem coarse_cost_descends :
    sizeOf 2 (coarse rOnly) = sizeOf 2 (coarse sOnly) := by decide

theorem coarse_keeps_a_positive_pair :
    0 < coarse rOnly ∧ 0 < coarse sOnly ∧ coarse rOnly = coarse sOnly := by
  decide

structure TwoPairs where
  ar : Nat
  as_ : Nat
  br : Nat
  bs : Nat
  deriving DecidableEq, Repr

def ca (s : TwoPairs) : Nat := s.ar + s.as_
def cb (s : TwoPairs) : Nat := s.br + s.bs

/-- First pair written only with `r`. Second pair empty. -/
def leftPair : TwoPairs := ⟨1, 0, 0, 0⟩

/-- First pair written only with `s`. Second pair written with `r`. -/
def rightPair : TwoPairs := ⟨0, 1, 1, 0⟩

theorem collision_not_forced :
    ca leftPair = ca rightPair ∧ cb leftPair ≠ cb rightPair ∧ leftPair ≠ rightPair := by
  decide

end WitnessedDifference.H3AccountThirteenth
