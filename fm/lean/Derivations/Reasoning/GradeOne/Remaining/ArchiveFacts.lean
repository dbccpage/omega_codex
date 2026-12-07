import Reasoning.GradeOne.Remaining.ArchiveData

namespace Reasoning.GradeOne.Remaining.ArchiveFacts
open ArchiveData

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def column (rows : List (List Nat)) (i : Nat) := rows.map fun r => r[i]?.getD 0

-- OWE-6098
theorem registered_stages : column stageCases 0 = List.range 101 ∧
    2*stageCases.length=202 ∧ (column stageCases 1).sum=1033 := by decide

-- OWE-6104
def magma (x y : Int) := 2*x-y
theorem pilot_answers : magma (magma 3 2) 1 = 7 ∧ magma 3 (magma 2 1) = 3 ∧
    ([1,2,3].all fun cut => !([1,2,3].all fun edge : Nat => edge != cut)) = true := by decide

-- OWE-6139
theorem answer_types : evidenceRows.length = 108 ∧
    ([0,1,2].map fun k => (column evidenceRows 0).count k) = [98,9,1] ∧
    ([0,1,2].map fun k => (column evidenceRows 1).count k) = [52,43,13] := by decide

-- OWE-6140
theorem clause_totals : ([2,3,4,5,6].map fun k => (column evidenceRows k).sum) =
    [651,491,3,167,404] ∧ 651+491+3=1145 := by decide

-- OWE-6141
theorem losses : lossRows.length=102 ∧
    ((List.range 6).map fun k => (column lossRows k).sum) = [810,307,182,103,102,98] := by decide

-- OWE-6142: the retained code also fires the lost-repair guard.
def fixtureRefusals (positive repair : Bool) := (if positive then [] else ["RR-NO-POSITIVE"]) ++
    (if repair then [] else ["RR-NO-FLIP"])
theorem refusal_cascade : fixtureRefusals false false = ["RR-NO-POSITIVE","RR-NO-FLIP"] ∧
    fixtureRefusals false false ≠ ["RR-NO-POSITIVE"] := by decide

-- OWE-6145: agreement on all provided fixtures does not determine a predicate elsewhere.
theorem clause_alignment (fixtures : List Nat) (u : Nat) (outside : u ∉ fixtures) :
    (∀ x ∈ fixtures, (x ≠ u) ↔ True) ∧ ¬ ((u ≠ u) ↔ True) := by
  constructor
  · intro x hx
    exact ⟨fun _ => trivial, fun _ eq => outside (eq ▸ hx)⟩
  · intro h
    exact h.mpr trivial rfl

-- OWE-6146
theorem adapter_comparison : adapterRows.length=108 ∧ (column adapterRows 2).sum=107 ∧
    column (adapterRows.filter fun r => r[2]? == some 0) 0 = [23] := by decide

-- OWE-6147
theorem dropped_twins : let twins := adapterRows.filter fun r => r[1]? == some 1
    column twins 0 = [23,58,59,60,61,62,65,66,72] ∧ (column twins 3).sum=9 := by decide

-- OWE-6148
def sealed (policy cited : List String) := cited.all policy.contains
theorem axiom_policies :
    let old := ["propext","Quot.sound"]
    !sealed old ["Classical.choice"] && sealed (old++["Classical.choice"]) ["Classical.choice"] := by decide

-- OWE-6157
def moveFlags := [("ATTACH_2CELL",false), ("REMOVE_1CELL",false), ("CONTRACT_EDGE",true),
  ("GAUGE_TRANSFORM",true), ("LIFT_CARRIER",false), ("REFUSE_DESCENT",true), ("REWRITE_EXPRESSION",true)]
theorem classified_moves :
    (["ATTACH_2CELL","REMOVE_1CELL","CONTRACT_EDGE","GAUGE_TRANSFORM","REWRITE_EXPRESSION"].map
      fun n => moveFlags.lookup n) = [some false,some false,some true,some true,some true] := by decide

-- OWE-6348: clear denominators in a nonzero discrepancy of 10^-10 below 10^-9.
theorem tolerance_is_weaker : 0 < (1:Nat) ∧ 1*10^9 < 1*10^10 := by decide

end Reasoning.GradeOne.Remaining.ArchiveFacts
