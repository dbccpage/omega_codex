import Aleph.«0.0.2.2.0.DifferenceVocabulary»
import Aleph.«0.2.4.0.12.PrimitiveWitness»

/-!
# Aleph.«1.2.0.0.52.WitnessedComparison»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/WitnessedComparison.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.52.WitnessedComparison` is a filing address.
-/


/-! A witnessed relation and a comparison on the same ordered inputs. -/
set_option autoImplicit false

namespace OmegaCodex.Cosmos.WitnessedComparison

open PrimitiveVocabulary (Difference ZeroRelation Sameness NoSameness)
open OmegaCodexEschaton.PrimitiveWitness (WitnessedIrrefl irrefl_witness_ne)

universe u v w
variable {X : Type u} {V : Type v} {Y : Type w} {r : X → X → Prop}
variable {D : Difference X V} {Z : ZeroRelation V} {a b : X}

/-- Exact obstruction for a fixed relation, comparison, and zero predicate. -/
theorem detects_iff_no_zero_witness :
    (∀ x y, r x y → NoSameness D Z x y) ↔ ¬ ∃ x y, r x y ∧ Sameness D Z x y := by
  constructor
  · intro detects ⟨x, y, witness, zero⟩
    exact detects x y witness zero
  · intro disjoint x y witness zero
    exact disjoint ⟨x, y, witness, zero⟩

/-- The readout may forget everything except the feature it distinguishes here. -/
theorem nonzero_of_distinct_readings (read : X → Y) (apart : read a ≠ read b)
    (zero_agrees : Sameness D Z a b → read a = read b) : NoSameness D Z a b :=
  fun zero => apart (zero_agrees zero)

/-- Equality reflection is needed only at the designated pair for this route. -/
theorem witnessed_nonzero_of_zero_reflects_eq (witness : WitnessedIrrefl r a b)
    (reflects : Sameness D Z a b → a = b) : NoSameness D Z a b :=
  nonzero_of_distinct_readings id (irrefl_witness_ne witness.2 witness.1) reflects

/-- Compare one switch, returning true for different readings. False counts as zero. -/
def compareSwitch (read : X → Bool) (x y : X) : Bool := read x != read y

theorem switch_zero_iff (read : X → Bool) (x y : X) :
    Sameness (compareSwitch read) (· = false) x y ↔ read x = read y := by
  change (read x != read y) = false ↔ read x = read y
  cases read x <;> cases read y <;> decide

def RightSwitchDiffers (x y : Bool × Bool) : Prop := x.2 ≠ y.2

theorem right_switch_detects {x y : Bool × Bool} (witness : RightSwitchDiffers x y) :
    NoSameness (compareSwitch Prod.snd) (· = false) x y :=
  nonzero_of_distinct_readings Prod.snd witness (switch_zero_iff Prod.snd x y).mp

/-- Same panels, same witness and zero predicate. Only the selected switch changes. -/
theorem missed_right_switch :
    let a := (false, false)
    let b := (false, true)
    WitnessedIrrefl RightSwitchDiffers a b ∧
      (∀ x : Bool × Bool, Sameness (compareSwitch Prod.fst) (· = false) x x) ∧
      Sameness (compareSwitch Prod.fst) (· = false) a b ∧
      NoSameness (compareSwitch Prod.snd) (· = false) a b := by
  let a := (false, false)
  let b := (false, true)
  have witness : RightSwitchDiffers a b := by
    change false ≠ true
    decide
  exact ⟨⟨witness, fun _ loop => loop rfl⟩,
    fun x => (switch_zero_iff Prod.fst x x).2 rfl, rfl, right_switch_detects witness⟩

end OmegaCodex.Cosmos.WitnessedComparison
