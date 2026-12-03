import Tfqm.SzollosiLaurentPairing

/-!
Laurent exponents for M = [ A B ; B* -A* ], with six independent unit
phases and circ(a)[i,j] = a[(j-i) mod 3]. For a balanced sign charge
the three right columns have negative sign and the three left columns
positive sign. Transposition preserves this split. The theorem matches
their exponent multisets, so evaluation at any six unit phases cancels.
-/
namespace MUB.TwoCirculant

open MUB.SzollosiLaurentPairing

/-- Evaluate the archived signed Laurent exponents on M or its transpose. -/
def word (mask : Fin 64) (transpose : Bool) (col : Fin 6) : List Int :=
  (List.finRange 6).map fun symbol =>
    if transpose then
      ((List.finRange 6).map fun row => maskSign mask row * entryExponent col row symbol).sum
    else columnExponent mask col symbol

def left (mask : Fin 64) (t : Bool) := ([0,1,2] : List (Fin 6)).map (word mask t)
def right (mask : Fin 64) (t : Bool) := ([3,4,5] : List (Fin 6)).map (word mask t)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem balanced_columns_match :
    ∀ (mask : Fin 64) (t : Bool), positiveCount mask = 3 →
      (left mask t).Perm (right mask t) := by decide +kernel

/-- Dilation preserves the matching. In the character sum the right-hand
sign remains negative for odd k. Even k instead gives addition. -/
theorem scaled_words_match (mask : Fin 64) (t : Bool) (h : positiveCount mask = 3) (k : Int) :
    ((left mask t).map (fun w => w.map (k * ·))).Perm
      ((right mask t).map (fun w => w.map (k * ·))) :=
  (balanced_columns_match mask t h).map _

end MUB.TwoCirculant
