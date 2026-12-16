import Aleph.Sciences.Quantum.Majorana.ReadoutObstructions
import Aleph.«0.2.3.2.0.InstrumentReports»

/-!
Each charged setting returns one loop parity on the supplied closed records
of the 2×2 periodic complex. The old face syndrome is retained in the record.
-/

namespace Aleph.TorusReadoutCost

open MajoranaReadoutObstructions Obstruction InstrumentReports ExtensionMinimum

abbrev Closed := {e : E8 // d1 e = zeroV4}
def syndrome (e : Closed) := d1 e.val
def label (e : Closed) := loops e.val

def representative (bits : Bool × Bool) : Closed :=
  ⟨⟨bits.1,false,bits.1,false,bits.2,bits.2,false,false⟩, by
    rcases bits with ⟨p,q⟩
    cases p <;> cases q <;> decide⟩

theorem label_representative (bits : Bool × Bool) : label (representative bits) = bits := by
  rcases bits with ⟨p,q⟩
  cases p <;> cases q <;> rfl

theorem class_iff (x y : Closed) :
    (∃ v : V4, xorE8 x.val y.val = d0 v) ↔ label x = label y :=
  torus_loops_classify_closed x.val y.val x.property y.property

theorem obstruction : O syndrome label (representative (false,false)) (representative (true,false)) :=
  ⟨rfl, by decide⟩

/-- Even an arbitrary single Boolean sensor on the actual closed records collides
on two different coboundary classes. Its value can depend on the whole record. -/
theorem arbitrary_one_bit (f : Closed → Bool) :
    ∃ x y, O (fun e => (syndrome e, f e)) label x y := by
  obtain ⟨v,w,ne,same⟩ := torus_one_bit_insufficient (fun b => f (representative b))
  refine ⟨representative v, representative w, Prod.ext ?_ same, ?_⟩
  · exact (representative v).property.trans (representative w).property.symm
  · simpa only [label_representative] using ne

inductive Setting where | horizontal | vertical deriving DecidableEq, Repr

def read : Setting → Closed → Bool
  | .horizontal, e => (label e).1
  | .vertical, e => (label e).2

def loopPlan : List Setting := [.horizontal,.vertical]

def decode : V4 × List Bool → Bool × Bool
  | (_, h :: v :: _) => (h,v)
  | _ => (false,false)

theorem two_decode : Factors (record syndrome read loopPlan) label := ⟨decode, fun _ => rfl⟩

theorem two_lower : LowerBound (task syndrome read label) natCost List.length 2 := by
  intro plan feasible
  have decoded := (feasible_iff _ _ _ _).mp feasible
  cases plan with
  | nil => exact False.elim (answers_separate obstruction decoded rfl)
  | cons first rest =>
    cases rest with
    | nil =>
      obtain ⟨x,y,equal,different⟩ := arbitrary_one_bit (read first)
      have h : O syndrome label x y := ⟨congrArg Prod.fst equal, different⟩
      have same : read first x = read first y := congrArg Prod.snd equal
      exact False.elim (answers_separate h decoded (congrArg (fun a => [a]) same))
    | cons second tail => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

def two_queries : Attained (task syndrome read label) natCost List.length 2 where
  operation := loopPlan
  result := record syndrome read loopPlan
  applied := rfl
  preserved := retained _ _ _
  discharged := two_decode
  paid := rfl
  lower := two_lower

/-- Counts the closed configurations in a class as the eight-bit input ranges over 0…255. -/
def classSize (bits : Bool × Bool) : Nat :=
  ((List.range 256).filter (fun n =>
    let e := natToE8 n
    d1 e == zeroV4 && loops e == bits)).length

theorem census : classSize (false,false) = 8 ∧ classSize (false,true) = 8 ∧
    classSize (true,false) = 8 ∧ classSize (true,true) = 8 ∧
    ((List.range 256).filter (fun n => d1 (natToE8 n) == zeroV4)).length = 32 :=
  ⟨by decide, by decide, by decide, by decide, torus_closed_count⟩

theorem single_edge_excluded : ¬ ∃ e : Closed, e.val = singleEdgeE8 := by
  rintro ⟨⟨e,closed⟩,rfl⟩
  exact torus_single_edge_open_defect closed

#print axioms class_iff
#print axioms arbitrary_one_bit
#print axioms two_queries
#print axioms census

end Aleph.TorusReadoutCost
