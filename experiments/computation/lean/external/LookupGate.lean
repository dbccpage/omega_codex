import Nc.SlpCalc

namespace ComputationReview.LookupGate.External

open Unc

/-- Two explicit operand rows followed by one predicate row in the upstream program model. -/
theorem table_in_three_rows {D : ℕ} (hD : 1 < D) (r : ℕ → ℕ → Prop) :
    let inp (b : Bool) (x : Fin D × Fin D) := if b then x.2 else x.1
    SlpN inp 3 {ind (fun x : Fin D × Fin D => r x.1.val x.2.val)} := by
  intro inp
  let H := Set.range (fun b x => (inp b x : ℕ))
  have left : Cost D H 0 (fun x : Fin D × Fin D => x.1.val) := Cost.base ⟨false, rfl⟩
  have right : Cost D H 0 (fun x : Fin D × Fin D => x.2.val) := Cost.base ⟨true, rfl⟩
  have gate : CostP D H 1 (fun x : Fin D × Fin D => r x.1.val x.2.val) :=
    CostP.rel hD r left right
  have inputs : SlpN inp 2 H := by simpa [H] using SlpN.inputs (by omega : 0 < D) inp
  have full := Cost.run (by omega : 0 < D) gate (Set.Subset.rfl (s := H)) inputs
  exact full.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

#print axioms table_in_three_rows

end ComputationReview.LookupGate.External
