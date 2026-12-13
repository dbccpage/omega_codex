import Aleph.«0.4.2.3.1.SignedCutMomentParity»
import Aleph.«0.4.1.8.1.IsingRingPurity»

/-!
# Signed square phase and moment check
Source: PO-000 §6.6.1 and signed_cut_purity.py.
On the unit-weight square, enumerate the four copies of the two-bit strings
in the reduced-state phase contraction. Compare the resulting integer
moments to the independent ordered-edge expansion. The rational
coefficients are formal cosine coefficients.
AuthorityEffect: None.
-/

namespace Aleph.SignedCutProducts.Square

open Aleph.IsingRingPurity

private def rectangle (negative : List Nat) (x x' y y' : Nat) : Int :=
  let d v := energy 4 negative x v - energy 4 negative x' v
  d y - d y'

private def rectangles (negative : List Nat) : List Int :=
  let states := configurations 4
  states.flatMap fun x => states.flatMap fun x' =>
    states.flatMap fun y => states.map fun y' => rectangle negative x x' y y'

private def phaseMoment (negative : List Nat) (order : Nat) : Int :=
  ((rectangles negative).map fun w => w ^ order).sum

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem phaseMoments_match (k : Fin 5) :
    phaseMoment [] k.val = numerator k.val false ∧
      phaseMoment [0] k.val = numerator k.val true := by
  revert k
  decide

set_option maxRecDepth 8192 in
/-- The real part at the quarter turn comes from the same rectangles. -/
theorem quarterTurnPhase_matches_contraction :
    ((rectangles []).map fun w => (quarterTurn (w / 4)).1).sum = purityNumerator 4 [] ∧
    ((rectangles [0]).map fun w => (quarterTurn (w / 4)).1).sum = purityNumerator 4 [0] := by
  decide

private def factorial : Nat → Rat
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Rat) * factorial k

def formalCosineCoefficient (negative : List Nat) (k : Nat) : Rat :=
  if k % 2 = 0 then
    (-1 : Rat) ^ (k / 2) * (phaseMoment negative k : Rat) / (256 * factorial k)
  else 0

set_option maxRecDepth 8192 in
theorem formalCosine_onset :
    (∀ k : Fin 4, formalCosineCoefficient [] k.val = formalCosineCoefficient [0] k.val) ∧
      formalCosineCoefficient [] 4 - formalCosineCoefficient [0] 4 = 32 := by
  decide +kernel

#print axioms phaseMoments_match
#print axioms quarterTurnPhase_matches_contraction
#print axioms formalCosine_onset
end Aleph.SignedCutProducts.Square
