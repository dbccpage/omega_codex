import Aleph.«0.4.1.10.0.XiArithmetic»

/-! # Exact symbolic density lift

Store the sign and rational radicand of each projector entry, not an
approximation of its square root. Zero has a canonical positive sign.
The carrier uses positions in the supplied integer list as coordinates.
-/

namespace Aleph.ConditionalDensity

/-- Read as `(-1)^negative * sqrt(radicand)`. This is a symbolic encoding,
not a type of real numbers or a general-purpose radical algebra. -/
structure SignedRadical where
  negative : Bool
  radicand : Rat
  deriving DecidableEq, Repr

/-- A density lift is available only on positive mass. -/
structure DensityLift where
  coordinates : List Int
  nonzeroMass : mass coordinates ≠ 0

def densityLift? (xs : List Int) : Option DensityLift :=
  if h : mass xs = 0 then none else some ⟨xs, h⟩

def DensityLift.weight (d : DensityLift) (i : Fin d.coordinates.length) : Rat :=
  (d.coordinates[i.val].natAbs : Rat) / (mass d.coordinates : Rat)

def DensityLift.amplitude (d : DensityLift) (i : Fin d.coordinates.length) : SignedRadical :=
  ⟨decide (d.coordinates[i.val] < 0), d.weight i⟩

/-- The entry of the outer product of the signed square-root amplitudes. -/
def DensityLift.entry (d : DensityLift) (i j : Fin d.coordinates.length) : SignedRadical :=
  let x := d.coordinates[i.val]
  let y := d.coordinates[j.val]
  ⟨(decide (x ≠ 0) && decide (y ≠ 0)) && (decide (x < 0) != decide (y < 0)),
    d.weight i * d.weight j⟩

theorem DensityLift.weight_nonneg (d : DensityLift) (i : Fin d.coordinates.length) :
    0 ≤ d.weight i := by
  unfold DensityLift.weight
  rw [Rat.div_def]
  exact Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _)
    (Rat.le_of_lt (Rat.inv_pos.mpr (by
      exact_mod_cast Nat.pos_of_ne_zero d.nonzeroMass)))

theorem DensityLift.entry_comm (d : DensityLift) (i j : Fin d.coordinates.length) :
    d.entry i j = d.entry j i := by
  dsimp only [DensityLift.entry]
  have hb : ∀ a b : Bool, (a != b) = (b != a) := by decide
  rw [Bool.and_comm (decide (d.coordinates[i.val] ≠ 0)),
    hb (decide (d.coordinates[i.val] < 0)), Rat.mul_comm]

/-- The diagonal entry is the rational weight itself (encoded as its square
under a nonnegative square root). -/
theorem DensityLift.diagonal (d : DensityLift) (i : Fin d.coordinates.length) :
    d.entry i i = ⟨false, d.weight i * d.weight i⟩ := by
  simp [DensityLift.entry]

/-- Sum of diagonal weights; the proof is exact over rationals. -/
theorem DensityLift.trace_one (d : DensityLift) :
    weightSum (d.coordinates.map Int.natAbs) (mass d.coordinates : Rat) = 1 :=
  weights_sum_to_one d.coordinates d.nonzeroMass

theorem densityLift?_refuses_zero {xs : List Int} (h : mass xs = 0) :
    densityLift? xs = none := by simp [densityLift?, h]

end Aleph.ConditionalDensity
