import Aleph.Sciences.Relativity.BoxReggeAction
import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
Integer quarter-turn deficits on a supplied finite table of box hinges. A zone
is varied as a whole. The zone sums determine every first variation while two
tables with the same sums can have different per-hinge deficits.
-/

namespace Aleph.ZoneStationarity

open WitnessedDifference.BoxReggeAction Obstruction

def flatPair : List Hinge := [⟨4,0⟩, ⟨4,0⟩]

def hingeReadings (table : List Hinge) : List Int := table.map deficit

theorem zones_agree : zoneTotal flatPair = zoneTotal mixedTable := by
  funext z
  by_cases hz : z = 0
  · subst hz
    decide
  · simp [flatPair, mixedTable, zoneTotal, deficit, Ne.symm hz]

theorem hidden_deficits : O zoneTotal hingeReadings flatPair mixedTable :=
  ⟨zones_agree, by decide⟩

theorem no_hinge_decoder : ¬ Factors zoneTotal hingeReadings := O_blocks_factors _ _ hidden_deficits

theorem same_variation {tables other : List Hinge} (h : zoneTotal tables = zoneTotal other)
    (L : Nat → Int) (z : Nat) (e : Int) :
    action tables (fun w => L w + e * unit z w) - action tables L =
    action other (fun w => L w + e * unit z w) - action other L := by
  rw [first_variation, first_variation, h]
  omega

theorem stationary_from_report {t s : List Hinge} (fixed : Nat → Bool) (m : Nat)
    (ht : ∀ i ∈ t, i.zone < m) (hs : ∀ i ∈ s, i.zone < m) (h : zoneTotal t = zoneTotal s) :
    Stationary t fixed ↔ Stationary s fixed := by
  rw [stationary_iff t fixed m ht, stationary_iff s fixed m hs, h]

theorem stationary_pair :
    Stationary flatPair (fun _ => false) ∧ Stationary mixedTable (fun _ => false) ∧
    hingeReadings flatPair = [0,0] ∧ hingeReadings mixedTable = [-1,1] :=
  ⟨flat_stationary flatPair (by decide) _, per_zone_weaker.1, by decide, by decide⟩

/-- The four-cube boundary retains its positive free-zone variation regardless of the boundary mask. -/
theorem four_cube_control (fixed : Nat → Bool) (z : Nat) (hz : z < 4) (free : fixed z = false) :
    ¬ Stationary tess fixed := tess_no_stationary_geometry fixed z hz free

#print axioms hidden_deficits
#print axioms same_variation
#print axioms stationary_from_report

end Aleph.ZoneStationarity
