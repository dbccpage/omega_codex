import FromU0ToComputation.CyclotomicQFT

namespace ComputationReview.PhaseEncoding
open FromU0ToComputation.CyclotomicQFT

private theorem two_mul (a : Int) : 2*a=a+a := by omega
private theorem three_mul (a : Int) : 3*a=a+a+a := by omega
private theorem six_mul (a : Int) : 6*a=(a+a+a)+(a+a+a) := by omega

/-- Expand only the three small integer coefficients in the accounting identities. -/
local macro "expand_int" : tactic => `(tactic|
  simp only [two_mul, three_mul, six_mul,
    Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul] at *)

private theorem log2_power (k : Nat) : (2^k).log2 = k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have pos := Nat.two_pow_pos k
    rw [Nat.pow_succ, Nat.log2_def, if_pos (by omega)]
    have half : 2^k*2/2 = 2^k := by omega
    rw [half,ih]

/-- Only the ordinary unsigned binary field for a controlled phase's exponent is charged. -/
def literalBits {n : Nat} : List (QGate n) → Int
  | [] => 0
  | .cphase _ _ p :: gs => ((p.log2 : Int) + 1) + literalBits gs
  | _ :: gs => literalBits gs

theorem literalBits_append {n : Nat} (a b : List (QGate n)) :
    literalBits (a ++ b) = literalBits a + literalBits b := by
  induction a with
  | nil => simp [literalBits]
  | cons g gs ih => cases g <;> simp [literalBits, ih, Int.add_assoc]

theorem cphase_bits (n q : Nat) (hq : q < n) (m : Nat) (hm : m ≤ q) :
    2 * literalBits (cphaseChain n q hq m hm) =
      (m : Int) * (2 * ((n : Int) - q) + m - 1) := by
  induction m with
  | zero => simp [cphaseChain, literalBits]
  | succ m ih =>
    have prev := ih (by omega)
    have expo : ((n - 1 - q + m : Nat) : Int) = (n : Int) - 1 - q + m := by omega
    simp only [cphaseChain, literalBits_append, literalBits, log2_power, Int.natCast_succ]
    rw [expo]
    expand_int
    omega

theorem prefix_bits (n s : Nat) (hs : s ≤ n) :
    6 * literalBits (qftNoSwapPrefix n s hs) =
      3 * s * (n : Int) * ((n : Int)-1) - (s : Int) * ((s : Int)-1) * ((s : Int)+1) := by
  induction s with
  | zero => simp [qftNoSwapPrefix, literalBits]
  | succ s ih =>
    let q := n - 1 - s
    have hq : q < n := by dsimp [q]; omega
    have qval : (q : Int) = (n : Int) - 1 - s := by dsimp [q]; omega
    have prev := ih (by omega)
    have stage := cphase_bits n q hq q (Nat.le_refl q)
    simp only [qftNoSwapPrefix, literalBits_append, qftStageGates, literalBits, Int.natCast_succ]
    rw [qval] at stage
    dsimp only [q] at stage
    expand_int
    have comm := Int.mul_comm (n : Int) (s : Int)
    omega

theorem swap_bits (n k : Nat) (hk : k ≤ n / 2) :
    literalBits (bitRevSwapsPrefix n k hk) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [bitRevSwapsPrefix, literalBits_append, literalBits, Int.add_zero]
    exact ih (by omega)

theorem circuit_literal_bits (n : Nat) :
    6 * literalBits (qftCircuitGates n) = (n : Int) * ((n : Int)-1) * (2*(n : Int)-1) := by
  have h := prefix_bits n n (Nat.le_refl n)
  simp only [qftCircuitGates, literalBits_append, qftNoSwapGates, bitRevSwapGates, swap_bits, Int.add_zero]
  expand_int
  omega

end ComputationReview.PhaseEncoding
