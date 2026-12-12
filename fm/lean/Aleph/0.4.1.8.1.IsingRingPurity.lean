import Aleph.«0.4.1.8.0.AlternatingRing»

/-!
# Exact alternating Ising ring purity at the quarter-turn endpoint

Source: PO-000 §6.6.1 and `code/signed_cut_purity.py`.
A configuration has equal amplitude modulus and phase determined by its signed
Ising energy. At θ = π/8 the energy differences on the specified fibers are
multiples of four, so the reduced matrix entries use Gaussian integer sums.
Their squared moduli give the numerator over 2^(2 * size).

AuthorityEffect: None.
-/

set_option autoImplicit false

namespace Aleph.IsingRingPurity

open AlternatingRing (pm prefactorNum prefactorDen)

/-- Two bit strings encode the even and odd sites of the ring. -/
def spin (even odd site : Nat) : Int :=
  pm (Nat.testBit (if site % 2 = 0 then even else odd) (site / 2))

def energy (size : Nat) (negative : List Nat) (even odd : Nat) : Int :=
  ((List.range size).map fun site =>
    pm (negative.contains site) * spin even odd site * spin even odd ((site + 1) % size)).sum

def configurations (size : Nat) : List Nat :=
  List.range (2 ^ (size / 2))

def energyDifferences (size : Nat) (negative : List Nat) (even other : Nat) : List Int :=
  (configurations size).map fun odd => energy size negative even odd - energy size negative other odd

def allDifferencesDivisibleByFour (size : Nat) (negative : List Nat) : Bool :=
  (configurations size).all fun even =>
    (configurations size).all fun other =>
      (energyDifferences size negative even other).all fun d => decide (d % 4 = 0)

/-- The real and imaginary parts of i to the given integer power. -/
def quarterTurn (power : Int) : Int × Int :=
  match power % 4 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

def reducedNumerator (size : Nat) (negative : List Nat) (even other : Nat) : Int × Int :=
  (energyDifferences size negative even other).foldl
    (fun (re, im) d =>
      let phase := quarterTurn (d / 4)
      (re + phase.1, im + phase.2))
    (0, 0)

def purityNumerator (size : Nat) (negative : List Nat) : Int :=
  ((configurations size).flatMap fun even =>
    (configurations size).map fun other =>
      let (re, im) := reducedNumerator size negative even other
      re * re + im * im).sum

def endpointPurity (size : Nat) (negative : List Nat) : Rat :=
  (purityNumerator size negative : Rat) / ((2 : Rat) ^ (2 * size))

def endpointGap (size : Nat) : Rat :=
  endpointPurity size [] - endpointPurity size [0]

theorem square_endpoint :
    allDifferencesDivisibleByFour 4 [] = true ∧
    allDifferencesDivisibleByFour 4 [0] = true ∧
    allDifferencesDivisibleByFour 4 [0, 3] = true ∧
    endpointPurity 4 [] = 1 / 2 ∧ endpointPurity 4 [0] = 3 / 8 ∧
    endpointPurity 4 [0, 3] = 1 / 2 := by
  decide +kernel

theorem hexagon_endpoint :
    allDifferencesDivisibleByFour 6 [] = true ∧
    allDifferencesDivisibleByFour 6 [0] = true ∧
    allDifferencesDivisibleByFour 6 [0, 5] = true ∧
    endpointPurity 6 [] = 17 / 64 ∧ endpointPurity 6 [0] = 19 / 64 ∧
    endpointPurity 6 [0, 5] = 17 / 64 := by
  decide +kernel

theorem square_gap_matches_prefactor :
    endpointGap 4 = (prefactorNum 4 : Rat) / (prefactorDen 4 : Rat) := by
  rcases square_endpoint with ⟨_, _, _, hp, hm, _⟩
  rw [endpointGap, hp, hm, AlternatingRing.square_prefactor_rat]
  decide +kernel

theorem hexagon_gap_matches_prefactor :
    endpointGap 6 = (prefactorNum 6 : Rat) / (prefactorDen 6 : Rat) := by
  rcases hexagon_endpoint with ⟨_, _, _, hp, hm, _⟩
  rw [endpointGap, hp, hm, AlternatingRing.hexagon_prefactor_rat]
  decide +kernel

end Aleph.IsingRingPurity
