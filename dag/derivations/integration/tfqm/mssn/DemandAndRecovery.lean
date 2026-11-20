import Paper001

namespace OmegaCodex.TFQM.MSSN

/-- Cardinality accounting fails when the requested discharge is absent. -/
theorem absent_discharge_breaks_count :
    (removeAll [0] [1]).length ≠ [0].length - [1].length := by decide

/-- A birth overlapping the survivors preserves the length equation but breaks uniqueness. -/
theorem overlapping_birth_breaks_nodup :
    ((removeAll [0] []) ++ [0]).length = 2 ∧
      ¬ ((removeAll [0] []) ++ [0]).Nodup := by decide

/-- Refining a collapsed pair by a supplied distinguishing bit preserves the old report. -/
theorem tagged_pair {A R : Type} (report : A → R) (tag : A → Fin 2) (a b : A)
    (collapsed : report a = report b) (separated : tag a ≠ tag b) :
    (report a, tag a) ≠ (report b, tag b) ∧
      (report a, tag a).1 = (report b, tag b).1 :=
  ⟨(supplied_tag_separates report tag a b separated).1, collapsed⟩

/-- A supplied tag that is constant gives the same refined report on this distinct pair. -/
theorem constant_tag_leaves_pair_collapsed :
    (false : Bool) ≠ true ∧
      (fun _ : Bool => ((), (0 : Fin 2))) false = (fun _ : Bool => ((), (0 : Fin 2))) true :=
  ⟨fun h => Bool.noConfusion h, rfl⟩

#print axioms absent_discharge_breaks_count
#print axioms overlapping_birth_breaks_nodup
#print axioms tagged_pair
#print axioms constant_tag_leaves_pair_collapsed
#print axioms demand_accounting
#print axioms supplied_tag_separates
#print axioms old_image_injective
#print axioms off_image_not_implied
#print axioms observation_not_implied
#print axioms repair_not_implied

end OmegaCodex.TFQM.MSSN
