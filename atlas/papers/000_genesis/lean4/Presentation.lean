import Paper001
import SnCarrierDischarge
import SnTheorems

namespace Eschaton.Presentation

/-- The extra bit is supplied on the records. Forgetting it recovers the constant report. -/
theorem tagged_pair :
    (((), (0 : Fin 2)) : Unit × Fin 2) ≠ ((), 1) ∧
      (((), (0 : Fin 2)) : Unit × Fin 2).1 = () ∧ (((), (1 : Fin 2)) : Unit × Fin 2).1 = () :=
  supplied_tag_separates (fun _ : Fin 2 => ()) id 0 1 (by decide)

/-- Recovery on two old values coexists with accepting a third value as an old one. -/
def decoder : Option Bool → Sum Bool Unit
  | some b => .inl b
  | none => .inl false

theorem recovery_with_alias :
    (∀ b, decoder (some b) = .inl b) ∧ decoder none = .inl false :=
  ⟨fun _ => rfl, rfl⟩

#print axioms tagged_pair
#print axioms recovery_with_alias
#print axioms old_image_injective
#print axioms refusal_token_not_recovered
#print axioms carrier_card_table_disagrees_with_higher
#print axioms SnTheorems.old_image_base
#print axioms SnTheorems.ground_carrier_empty
end Eschaton.Presentation
