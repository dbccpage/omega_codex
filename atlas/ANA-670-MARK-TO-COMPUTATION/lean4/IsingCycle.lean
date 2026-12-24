namespace IsingCycle

-- Equal coupling and graph-state time. A cut in a cycle has even size.
-- After removing a common phase the signed numerator of an amplitude is i^(cut size).
def amplitude (sites word : Nat) : Int :=
  let cuts := ((List.range sites).filter fun i =>
    word.testBit i != word.testBit ((i + 1) % sites)).length
  if cuts / 2 % 2 = 0 then 1 else -1

def insertPair (background i j value : Nat) : Nat :=
  background + (value % 2) * 2^i + (value / 2) * 2^j

def pairEntryFor (amp : Nat → Int) (sites i j row col : Nat) : Int :=
  ((List.range (2^sites)).map fun background =>
    if background.testBit i || background.testBit j then 0
    else amp (insertPair background i j row) * amp (insertPair background i j col)).sum

def pairEntry (sites i j row col : Nat) : Int := pairEntryFor (amplitude sites) sites i j row col

def pairIsMixed (sites i j : Nat) : Bool :=
  (List.range 4).all fun row => (List.range 4).all fun col =>
    pairEntry sites i j row col == (if row = col then (2^(sites-2) : Nat) else 0)

def starFor (amp : Nat → Int) (sites vertex : Nat) : Int :=
  ((List.range (2^sites)).map fun word =>
    let left := (vertex + sites - 1) % sites
    let right := (vertex + 1) % sites
    let sign : Int := if word.testBit left != word.testBit right then -1 else 1
    sign * amp word * amp (word ^^^ 2^vertex)).sum

def star (sites vertex : Nat) : Int := starFor (amplitude sites) sites vertex

/-- Site zero receives a Pauli Z pulse after the five-site preparation. -/
def pulsed (word : Nat) : Int :=
  if word.testBit 0 then -(amplitude 5 word) else amplitude 5 word

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem five_site_pairs :
    ((List.range 5).all fun i => (List.range 5).all fun j =>
      i >= j || pairIsMixed 5 i j) = true := by decide

theorem five_site_stars : (List.range 5).map (star 5) = [-32, -32, -32, -32, -32] := by decide

theorem four_site_boundary :
    pairIsMixed 4 0 1 = true ∧ pairIsMixed 4 0 2 = false := by decide

theorem pulse_preserves_every_pair :
    ((List.range 5).all fun i => (List.range 5).all fun j => i >= j ||
      (List.range 4).all fun row => (List.range 4).all fun col =>
        pairEntryFor pulsed 5 i j row col == pairEntry 5 i j row col) = true := by decide

theorem pulse_reverses_central_star :
    star 5 0 = -32 ∧ starFor pulsed 5 0 = 32 := by decide

/-- For a positive denominator b, the larger absolute prediction error is at least b/b. -/
theorem common_prediction_error (a b : Int) :
    b.natAbs ≤ max (a + b).natAbs (a - b).natAbs := by omega

end IsingCycle
