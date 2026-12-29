import Aleph.«1.2.0.0.54.LocalDifference»
import WitnessedDifference.ChshRepairFloor

namespace Aleph.Unpointed.LocalDifference

open WitnessedDifference.ChshRepairFloor (prBox)

/-- Four context positions in the order 00, 01, 11, 10. Each
overlap is shared by one setting of Alice or Bob. -/
def prNext (x y : Bool) : Bool × Bool := (y, !x)

def sharedIsAlice (c : Bool × Bool) : Bool := c.1 == c.2

theorem pr_overlap_is_shared :
    ∀ x y : Bool,
      if sharedIsAlice (x, y) then
        (prNext x y).1 = x ∧ (prNext x y).2 ≠ y
      else
        (prNext x y).2 = y ∧ (prNext x y).1 ≠ x := by
  decide

def prCover : Cover :=
  ⟨Bool × Bool, Bool × Bool, id, fun c => prNext c.1 c.2⟩

def prOutcome (x y a : Bool) : Bool := if x && y then !a else a

def overlapBit (alice x y a : Bool) : Bool :=
  if alice then a else prOutcome x y a

private def restriction (alice x y : Bool) : Map boolModel boolModel :=
  ⟨overlapBit alice x y, by
    intro a
    change overlapBit alice x y (!a) = !(overlapBit alice x y a)
    cases alice <;> cases x <;> cases y <;> rfl⟩

/-- Each local section is Alice's bit and determines the two
supported outcomes. The overlap restrictions read the common bit. -/
def prSupport : Presheaf prCover where
  localPair _ := boolModel
  overlapPair _ := boolModel
  restrictLeft c := restriction (sharedIsAlice c) c.1 c.2
  restrictRight c :=
    let next := prNext c.1 c.2
    restriction (sharedIsAlice c) next.1 next.2

def bitIndex (b : Bool) : Nat := if b then 1 else 0

def outcomeIndex (x y a b : Bool) : Nat :=
  8 * bitIndex x + 4 * bitIndex y + 2 * bitIndex a + bitIndex b

/-- The supported pair is exactly the positive support of DER-200's
PR table. -/
theorem pr_table_support :
    ∀ x y a b : Bool, prBox (outcomeIndex x y a b) = 1 ↔ b = prOutcome x y a := by
  decide

/-- With the table's scale 2, there is one unit at each common local bit. -/
theorem pr_table_matching_overlap :
    ∀ x y a b : Bool,
      prBox (outcomeIndex x y a false) + prBox (outcomeIndex x y a true) = 1 ∧
      prBox (outcomeIndex x y false b) + prBox (outcomeIndex x y true b) = 1 := by
  decide

theorem pr_no_section : ¬ Nonempty (Section prSupport) := by
  rintro ⟨⟨s, hs⟩⟩
  have h00 : s (false, false) = s (false, true) := hs (false, false)
  have h01 : s (false, true) = Bool.not (s (true, true)) := hs (false, true)
  have h11 : s (true, true) = s (true, false) := hs (true, true)
  have h10 : s (true, false) = s (false, false) := hs (true, false)
  exact boolModel.ends.free (s (true, true)) (h01.symm.trans (h00.symm.trans (h10.symm.trans h11.symm)))

/-- Cover independent of a first point. Identity restrictions on a
triangle give a section, as in a one-context diagram. -/
def untwistedTriangle : Presheaf triangle :=
  ⟨fun _ => boolModel, fun _ => boolModel, fun _ => identityMap boolModel,
    fun _ => identityMap boolModel⟩

theorem triangle_can_glue : Nonempty (Section untwistedTriangle) :=
  ⟨⟨fun _ => false, fun _ => rfl⟩⟩

end Aleph.Unpointed.LocalDifference

#print axioms Aleph.Unpointed.LocalDifference.pr_table_support
#print axioms Aleph.Unpointed.LocalDifference.pr_table_matching_overlap
#print axioms Aleph.Unpointed.LocalDifference.pr_no_section
#print axioms Aleph.Unpointed.LocalDifference.triangle_can_glue
#print axioms Aleph.Unpointed.LocalDifference.pr_overlap_is_shared
