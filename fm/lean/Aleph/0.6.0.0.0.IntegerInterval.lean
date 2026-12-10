/-!
`Aleph.«0.6.0.0.0.IntegerInterval»` defines an integer vacuum speed bound for one
coordinate step. A proper-time step `dtau` is an `Int` witness of
`(c * dtau) ^ 2 + dx ^ 2 = (c * dt) ^ 2`, where the ceiling `c` is a `Nat`
parameter. A proper-time step requires `dx ^ 2` at most `(c * dt) ^ 2`.
Stem `Demand`: a superluminal proper-time step is demanded and this file refuses it.

AuthorityEffect: None.
Results hold on the vacuum ceiling term supplied with the step: the
parameter `c` and the integer relation
`(c * dtau) ^ 2 + dx ^ 2 = (c * dt) ^ 2`.
DAG section: aleph:sec_17.
This file restates aleph_001.lean lines 10943-11270.
-/

namespace Aleph.IntegerInterval

/-- Class of one coordinate step against a vacuum ceiling `c`. -/
inductive VacuumVerdict where
  | subluminal
  | luminal
  | refusedSuperluminal
  deriving DecidableEq, Repr

/-- Compare `dx ^ 2` with `(c * dt) ^ 2` for ceiling parameter `c`. -/
def checkVacuumStep (c : Nat) (dx dt : Int) : VacuumVerdict :=
  if dx * dx < ((c : Int) * dt) * ((c : Int) * dt) then
    VacuumVerdict.subluminal
  else if dx * dx = ((c : Int) * dt) * ((c : Int) * dt) then
    VacuumVerdict.luminal
  else
    VacuumVerdict.refusedSuperluminal

/-- A square on `Int` is at least zero. -/
theorem sq_nonneg_int (z : Int) : 0 ≤ z * z := by
  by_cases hz : 0 ≤ z
  · exact Int.mul_nonneg hz hz
  · have hneg : 0 ≤ -z := by omega
    have heq : (-z) * (-z) = z * z := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact Int.mul_nonneg hneg hneg

/-- If `(c * dt) ^ 2 < dx ^ 2`, the step is refused and no proper-time
`dtau` meets `(c * dtau) ^ 2 + dx ^ 2 = (c * dt) ^ 2`. A proper-time step
requires speed at most the bound `c`. -/
theorem vacuum_superluminal_no_proper_time (c : Nat) (dx dt : Int)
    (hsup : ((c : Int) * dt) * ((c : Int) * dt) < dx * dx) :
    checkVacuumStep c dx dt = VacuumVerdict.refusedSuperluminal ∧
      ¬ ∃ dtau : Int,
        ((c : Int) * dtau) * ((c : Int) * dtau) + dx * dx =
          ((c : Int) * dt) * ((c : Int) * dt) := by
  refine ⟨?_, ?_⟩
  · unfold checkVacuumStep
    have hlt : ¬ dx * dx < ((c : Int) * dt) * ((c : Int) * dt) := by omega
    have heq : ¬ dx * dx = ((c : Int) * dt) * ((c : Int) * dt) := by omega
    rw [if_neg hlt, if_neg heq]
  · intro hex
    match hex with
    | ⟨dtau, hstep⟩ =>
      have hnn : 0 ≤ ((c : Int) * dtau) * ((c : Int) * dtau) :=
        sq_nonneg_int ((c : Int) * dtau)
      omega

/-- A proper-time witness keeps the step at or under the ceiling `c`. -/
theorem proper_time_step_at_most_c (c : Nat) (dx dt dtau : Int)
    (hstep :
      ((c : Int) * dtau) * ((c : Int) * dtau) + dx * dx =
        ((c : Int) * dt) * ((c : Int) * dt)) :
    dx * dx ≤ ((c : Int) * dt) * ((c : Int) * dt) := by
  have hnn : 0 ≤ ((c : Int) * dtau) * ((c : Int) * dtau) :=
    sq_nonneg_int ((c : Int) * dtau)
  omega

end Aleph.IntegerInterval
