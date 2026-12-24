import ClauseBound.Inst.Half

namespace ComputationReview.PartitionTable

open ClauseBound.Inst.Half

/-- The two inputs fit at weight two. The extreme piece needs six row bits and zero column bits. -/
theorem first_weight_labels :
    hF 2 1 = 2 ∧ pTab 8 = [1, 1, 2, 3, 5, 7, 11, 15, 22] ∧
      RrowF 2 4 = 60 ∧ RcolF 2 4 = 1 ∧ deltaF 2 = 67 ∧ padLen 2 = 1212153856 := by
  decide

/-- The lookup promise matters. An absent column on the first row hits the next row. -/
theorem absent_column :
    let flat : List (List Nat) := [[], [1]]
    let entries : List Int := [3, 5, 7, 11]
    lookT flat entries [] [2] = 7 ∧ lookT flat entries [1] [] = 7 ∧
      lookT flat entries [2] [] = 0 := by
  decide

end ComputationReview.PartitionTable
