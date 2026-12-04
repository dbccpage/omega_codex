/-
  WAVE5 sketch — Lift non-uniqueness template on Fin-3 admitted instance.

  Two concrete lifts of the same ℓ¹ population law:
    L1: nonnegative real-encoded squares (Bool phase irrelevant to mass)
    L2: signed Int amplitudes with same squares

  Shows "same sheet, different fibers" without claiming Hilbert uniqueness
  or three non-isomorphic continuous lifts (W5.7 full programme still open).

  AuthorityEffect: None. Mathlib-free.
-/
import «004_wave4_surplus»

namespace Wave5

open Wave3 Wave4

/-! ## Shared ℓ¹ law (population sheet) -/

/-- Population mass from absolute Int amplitudes (square sum). -/
def popMass (c : Fin 3 → Int) : Nat :=
  (c 0).natAbs * (c 0).natAbs + (c 1).natAbs * (c 1).natAbs + (c 2).natAbs * (c 2).natAbs

/-- Lift A: positive square roots of toy weights (integer where possible:
4→2, 1→1; sector 2 has weight 3 — use 0 remainder encoding honesty: we only
lift sectors 0,1 fully and leave residual as Nat weight without sqrt).

Bold simplification: use unit two-sector subsystem for clean non-uniqueness. -/
def liftPos : Fin 2 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1

def liftSigned : Fin 2 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1

def popMass2 (c : Fin 2 → Int) : Nat :=
  (c 0).natAbs * (c 0).natAbs + (c 1).natAbs * (c 1).natAbs

theorem same_sheet_lifts :
    popMass2 liftPos = 2 ∧ popMass2 liftSigned = 2 ∧ popMass2 liftPos = popMass2 liftSigned := by
  decide

/-- Coherent sums diverge (Rung 6 already): different lift predictions. -/
theorem lifts_separate_predictions :
    (liftPos 0 + liftPos 1) * (liftPos 0 + liftPos 1) = 4 ∧
    (liftSigned 0 + liftSigned 1) * (liftSigned 0 + liftSigned 1) = 0 ∧
    (4 : Int) ≠ 0 := by
  decide

/-- **W5.1 sketch.** At least two non-identical lifts of the same ℓ¹ sheet
(positive vs signed unit pair). Category-of-lifts formalization remains open. -/
theorem two_lifts_same_l1_different_mix :
    popMass2 liftPos = popMass2 liftSigned ∧
    (liftPos 0 + liftPos 1) * (liftPos 0 + liftPos 1) ≠
      (liftSigned 0 + liftSigned 1) * (liftSigned 0 + liftSigned 1) := by
  constructor
  · decide
  · decide

/-- Fence: not three continuous exotic lifts; not no_greatest_of_three instance. -/
def wave5_does_not_claim_three_exotics : True := True.intro

def wave5_does_not_claim_ng3_instance : True := True.intro

end Wave5
