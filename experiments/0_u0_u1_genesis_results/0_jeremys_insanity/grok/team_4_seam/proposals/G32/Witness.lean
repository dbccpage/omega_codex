/-!
G32. Evaluation stays true on both rows while authorization flips.
Evaluation does not determine authorization.
-/

set_option autoImplicit false

namespace GrokCosmos

structure G32Row where
  evaluation : Bool
  authorization : Bool

/-- Two-row table. Both evaluations are true. The authorization bit flips. -/
structure G32Table where
  row0 : G32Row
  row1 : G32Row

def g32Table : G32Table where
  row0 := { evaluation := true, authorization := true }
  row1 := { evaluation := true, authorization := false }

theorem g32_evaluation_true_both_rows :
    g32Table.row0.evaluation = true ∧ g32Table.row1.evaluation = true := by
  exact ⟨rfl, rfl⟩

theorem g32_authorization_flips :
    g32Table.row0.authorization ≠ g32Table.row1.authorization := by
  decide

theorem g32_evaluation_does_not_determine_authorization :
    ¬ ∃ f : Bool → Bool,
      f g32Table.row0.evaluation = g32Table.row0.authorization ∧
      f g32Table.row1.evaluation = g32Table.row1.authorization := by
  intro h
  rcases h with ⟨f, hf0, hf1⟩
  have contra : true = false := hf0.symm.trans hf1
  cases contra

end GrokCosmos
