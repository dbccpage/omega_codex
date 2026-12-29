/-
Recomposed into Aleph (Slice C, AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Quantum/Majorana/TorusDistance.lean at dbccpage/omega_codex pin 5eb6fab6adefea30ec142e2a336baf157911a226.
Mechanical changes only: this banner and import rewriting to Aleph.Sciences.* where applicable.
-/
/-
  MajoranaTorusDistance.lean

  Standalone Lean 4.33.0 check of the 2×2 periodic GF(2) carrier:
  d1 ∘ d0 = 0, 32 closed records, 8 coboundaries, 4 inhabited loop classes,
  no closed weight-1 record, least weight of a closed non-coboundary is 2,
  and the correction radius floor((2 - 1) / 2) is 0.

  The same carrier and the all-L Kitaev parity product already live in
  MajoranaReadoutObstructions.lean. This file does not re-declare those
  theorem names. It elaborates alone, with no import.

  Zero Mathlib. Zero `sorry`. Zero `native_decide`.
  AuthorityEffect: None.
-/

namespace MajoranaTorusDistance

structure V4 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
deriving DecidableEq, Repr

structure E8 where
  e0 : Bool
  e1 : Bool
  e2 : Bool
  e3 : Bool
  e4 : Bool
  e5 : Bool
  e6 : Bool
  e7 : Bool
deriving DecidableEq, Repr

def zeroV4 : V4 := ⟨false, false, false, false⟩

def natToV4 (n : Nat) : V4 :=
  ⟨n % 2 == 1, (n / 2) % 2 == 1, (n / 4) % 2 == 1, (n / 8) % 2 == 1⟩

def natToE8 (n : Nat) : E8 :=
  ⟨n % 2 == 1, (n / 2) % 2 == 1, (n / 4) % 2 == 1, (n / 8) % 2 == 1,
   (n / 16) % 2 == 1, (n / 32) % 2 == 1, (n / 64) % 2 == 1, (n / 128) % 2 == 1⟩

def d0 (v : V4) : E8 :=
  ⟨xor v.b0 v.b1, xor v.b1 v.b0, xor v.b2 v.b3, xor v.b3 v.b2,
   xor v.b0 v.b2, xor v.b1 v.b3, xor v.b2 v.b0, xor v.b3 v.b1⟩

def d1 (e : E8) : V4 :=
  ⟨xor (xor e.e0 e.e5) (xor e.e2 e.e4),
   xor (xor e.e1 e.e4) (xor e.e3 e.e5),
   xor (xor e.e2 e.e7) (xor e.e0 e.e6),
   xor (xor e.e3 e.e6) (xor e.e1 e.e7)⟩

def loops (e : E8) : Bool × Bool :=
  (xor e.e0 e.e1, xor e.e4 e.e6)

def weight (e : E8) : Nat :=
  (if e.e0 then 1 else 0) + (if e.e1 then 1 else 0) +
  (if e.e2 then 1 else 0) + (if e.e3 then 1 else 0) +
  (if e.e4 then 1 else 0) + (if e.e5 then 1 else 0) +
  (if e.e6 then 1 else 0) + (if e.e7 then 1 else 0)

def isCoboundary (e : E8) : Bool :=
  (List.range 16).any fun m => d0 (natToV4 m) == e

def nontrivialClosed (n : Nat) : Bool :=
  d1 (natToE8 n) == zeroV4 && not (isCoboundary (natToE8 n))

theorem boundary_square_zero (v : V4) : d1 (d0 v) = zeroV4 := by
  cases v with
  | mk b0 b1 b2 b3 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem closed_record_count :
    ((List.range 256).filter fun n => d1 (natToE8 n) == zeroV4).length = 32 := by
  decide

theorem coboundary_record_count :
    ((List.range 256).filter fun n => isCoboundary (natToE8 n)).length = 8 := by
  decide

theorem four_loop_classes_inhabited :
    ((List.range 256).filter fun n =>
        d1 (natToE8 n) == zeroV4 && loops (natToE8 n) == (false, false)).length ≠ 0 ∧
    ((List.range 256).filter fun n =>
        d1 (natToE8 n) == zeroV4 && loops (natToE8 n) == (false, true)).length ≠ 0 ∧
    ((List.range 256).filter fun n =>
        d1 (natToE8 n) == zeroV4 && loops (natToE8 n) == (true, false)).length ≠ 0 ∧
    ((List.range 256).filter fun n =>
        d1 (natToE8 n) == zeroV4 && loops (natToE8 n) == (true, true)).length ≠ 0 := by
  decide

theorem weight_one_records_are_open :
    ((List.range 256).filter fun n =>
        weight (natToE8 n) == 1 && d1 (natToE8 n) == zeroV4).length = 0 := by
  decide

theorem nontrivial_closed_min_weight_two :
    ((List.range 256).filter fun n =>
        nontrivialClosed n &&
          (weight (natToE8 n) == 0 || weight (natToE8 n) == 1)).length = 0 ∧
    ((List.range 256).filter fun n =>
        nontrivialClosed n && weight (natToE8 n) == 2).length ≠ 0 := by
  decide

theorem repair_radius_zero : (2 - 1) / 2 = 0 := by
  decide

end MajoranaTorusDistance
