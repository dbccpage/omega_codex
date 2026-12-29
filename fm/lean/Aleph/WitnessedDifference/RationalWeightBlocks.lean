import WitnessedDifference.ConstructiveRationalHost

namespace RationalWeightBlocks
open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ConstructiveRationalHost (ofInt_add)

def unit (n : Nat) (positive : 0 < n) : Q := Q.mk ⟨1, n, by omega⟩

def block (n : Nat) (positive : 0 < n) (weight : Nat) : List Q :=
  List.replicate (weight * n) (unit n positive)

def squareMass : List Q → Q
  | [] => 0
  | x :: xs => x*x + squareMass xs

private theorem mass_replicate (count : Nat) (x : Q) :
    squareMass (List.replicate count x) = Q.ofInt count * (x*x) := by
  induction count with
  | zero => exact (Q.zero_mul _).symm
  | succ count ih =>
    rw [List.replicate_succ, squareMass, ih, Int.natCast_succ, ofInt_add, Q.add_mul]
    change _ = _ + (1 : Q)*(x*x)
    rw [Q.one_mul, Q.add_comm]

theorem block_mass (n : Nat) (positive : 0 < n) (weight : Nat) :
    squareMass (block n positive weight) = Q.mk ⟨weight, n, by omega⟩ := by
  simp only [block, mass_replicate, unit, Q.ofInt, RawRat.ofInt, Q.mk_mul]
  apply Quotient.sound
  change ((↑(weight*n) : Int)*(1*1))*n = (weight : Int)*(1*((n : Int)*n))
  rw [Int.natCast_mul]
  simp [Int.mul_assoc]

def lift (weights : List Nat) (positive : 0 < weights.sum) : List (List Q) :=
  weights.map (block weights.sum positive)

private theorem flatten_blocks (weights : List Nat) (n : Nat) (positive : 0 < n) :
    (weights.map (block n positive)).flatten =
      List.replicate (weights.sum * n) (unit n positive) := by
  induction weights with
  | nil => simp
  | cons weight weights ih =>
    rw [List.map_cons, List.flatten_cons, ih, block, List.replicate_append_replicate,
      List.sum_cons, Nat.add_mul]

theorem coordinate_count (weights : List Nat) (positive : 0 < weights.sum) :
    (lift weights positive).flatten.length = weights.sum * weights.sum := by
  rw [lift, flatten_blocks, List.length_replicate]

theorem normalized (weights : List Nat) (positive : 0 < weights.sum) :
    squareMass (lift weights positive).flatten = 1 := by
  rw [lift, flatten_blocks]
  change squareMass (block weights.sum positive weights.sum) = 1
  rw [block_mass]
  apply Quotient.sound
  change (weights.sum : Int)*1 = 1*(weights.sum : Int)
  rw [Int.mul_one, Int.one_mul]

#print axioms block_mass
#print axioms coordinate_count
#print axioms normalized
end RationalWeightBlocks
