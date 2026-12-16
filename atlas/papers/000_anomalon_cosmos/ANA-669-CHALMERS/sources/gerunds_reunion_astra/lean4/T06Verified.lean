import WitnessedDifference.TsirelsonOperatorSOS
import WitnessedDifference.ChshRepairFloor
import WitnessedDifference.SignedBellReconstruction
import WitnessedDifference.NoSignallingCore

namespace T06Review

open WitnessedDifference.ChshRepairFloor
open scoped WitnessedDifference.TsirelsonOperatorSOS
open WitnessedDifference.TsirelsonOperatorSOS
  (M4I pA0 pA1 rB0 rB1 rS5 scal plusφ rational_instance)
open WitnessedDifference.SignedBellReconstruction (Report reconstruct)
open WitnessedDifference.NoSignallingCore
  (NoSignalling aliceMarg bobMarg checkNoSignalling_sound)

def p (j : Nat) : Int :=
  let c : Int := if xb j then (if yb j then -4 else 4) else 3
  5 + sgn (ab j) * sgn (bb j) * c

def orient (pos : Bool) (m : M4I) : M4I := if pos then m else -m

def raw40 (j : Nat) : Int :=
  let a := if xb j then pA1 else pA0
  let c := if yb j then rB1 else rB0
  plusφ ((scal 1 + orient (ab j) a) * (scal 5 + orient (bb j) c))

theorem bornCells : ∀ j : Fin 16, raw40 j.val = 2 * p j.val := by decide

theorem cells : (List.range 16).map p =
    [8,2,2,8, 8,2,2,8, 9,1,1,9, 1,9,9,1] := by decide

def q (x y a b : Nat) : Int := p (8*x + 4*y + 2*a + b)

theorem probFacts :
    (∀ j : Fin 16, 0 < p j.val) ∧
    (∀ c : Fin 4, ctxTotal p c.val = 20) ∧
    (∀ x y s : Fin 2, aliceMarg 2 q x.val y.val s.val = 10 ∧
                        bobMarg 2 q x.val y.val s.val = 10) := by decide

theorem ns : NoSignalling 2 2 2 2 q := checkNoSignalling_sound (by decide)

theorem tabScore : score p = 56 := by decide

theorem operatorScore : score p = 2 * plusφ rS5 := by
  rw [tabScore, rational_instance.2.2.2.1] <;> decide

def row (i : Nat) : Assign := ⟨xb i, yb i, ab i, bb i⟩

def loc : List (Nat × Assign) :=
  [(2,row 9),(2,row 6),(2,row 14),(2,row 1),
   (3,row 11),(3,row 4),(3,row 15),(3,row 0)]

theorem upperL :
    IsLocal 20 (marg loc) ∧ l1 p (marg loc) = 16 ∧
    (List.range 16).map (marg loc) =
      [8,2,2,8, 8,2,2,8, 7,3,3,7, 3,7,7,3] :=
  ⟨⟨loc, by decide, fun _ _ => rfl⟩, by decide, by decide⟩

def moments : Report := ⟨5,0,0,0,0,3,3,4,-4⟩

def z : List (Int × Assign) :=
  (reconstruct moments).map fun e =>
    (e.2, ⟨e.1.a0, e.1.a1, e.1.b0, e.1.b1⟩)

theorem upperZ :
    totalZ z = 80 ∧ negMass z = 16 ∧
    ∀ j : Fin 16, margZ z j.val = 4 * p j.val := by decide

theorem scaledAbs (k : Nat) :
    absI (score (scaleT k p)) = 56 * (k : Int) := by
  rw [score_scale, tabScore]
  have hk := Int.natCast_nonneg k
  unfold absI
  split <;> omega

theorem lowerL (k : Nat) (l : Nat → Int) (hl : IsLocal (20*k) l) :
    16 * (k : Int) ≤ l1 (scaleT k p) l := by
  have h := repair_floor (20*k) (scaleT k p) l hl
  rw [scaledAbs, Int.natCast_mul] at h
  omega

theorem exclusion (k : Nat) (hk : 0 < k) :
    ¬ IsLocal (20*k) (scaleT k p) := by
  intro hl
  have h := lowerL k _ hl
  rw [l1_self] at h
  omega

theorem lowerZ (k : Nat) (m : List (Int × Assign))
    (ht : totalZ m = 20 * (k : Int))
    (hc : ∀ j, j < 16 → margZ m j = scaleT k p j) :
    4 * (k : Int) ≤ negMass m := by
  have hs : score (margZ m) = score (scaleT k p) := by
    unfold score
    apply WitnessedDifference.EmpiricalRepair.sum_congr
    intro j hj
    rw [hc j hj]
  have h := signed_negativity_floor m
  rw [hs, scaledAbs, ht] at h
  omega

/-- Cross-denominator lower bound: any table `pD` at denominator `D`
matching `p / 20` (`20 * pD j = D * p j` on the 16 cells) satisfies
`4 * D ≤ 5 * l1 pD l` against every `IsLocal D l`, including at `D = 0`.
For `D > 0` and uniform inputs the joint distributions have
`TV = l1 / (8 * D)`, hence `TV ≥ 1/10`. -/
theorem cross_lowerL (D : Nat) (pD l : Nat → Int)
    (hpD : ∀ j, j < 16 → 20 * pD j = (D : Int) * p j)
    (hl : IsLocal D l) :
    4 * (D : Int) ≤ 5 * l1 pD l := by
  have hlip := (score_lipschitz pD l).1
  have h20 : 20 * (score pD - score l) ≤ 20 * l1 pD l := by omega
  have hloc := (local_score_bound D l hl).2
  have hsc : 20 * score pD = 56 * (D : Int) := by
    calc (20 : Int) * score pD
      _ = ((20 : Nat) : Int) * score pD := rfl
      _ = score (scaleT 20 pD) := (score_scale 20 pD).symm
      _ = score (scaleT D p) := by
          unfold score
          apply WitnessedDifference.EmpiricalRepair.sum_congr
          intro j hj
          exact congrArg (fun x => coeff j * x) (hpD j hj)
      _ = (D : Int) * score p := score_scale D p
      _ = 56 * (D : Int) := by rw [tabScore, Int.mul_comm]
  omega

/-- Cross-denominator exclusion: no table `l` at positive denominator `D > 0`
can both match `p / 20` (`20 * l j = D * p j` on the 16 cells) and satisfy `IsLocal D l`. -/
theorem cross_exclusion (D : Nat) (hD : 0 < D) (l : Nat → Int)
    (heq : ∀ j, j < 16 → 20 * l j = (D : Int) * p j) :
    ¬ IsLocal D l := by
  intro hl
  have h := cross_lowerL D l l heq hl
  rw [l1_self] at h
  omega

#print axioms bornCells
#print axioms cells
#print axioms probFacts
#print axioms ns
#print axioms tabScore
#print axioms operatorScore
#print axioms upperL
#print axioms upperZ
#print axioms scaledAbs
#print axioms lowerL
#print axioms exclusion
#print axioms lowerZ
#print axioms cross_lowerL
#print axioms cross_exclusion

end T06Review
