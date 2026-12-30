import Gln.AnabelianGeometry.ReciprocityLaw.Prym.PartBasis
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Steps

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
open PartBasis

theorem chevalleyWeil : ChevalleyWeil := by
  intro K _ _ X g p _ O θ hg hX hO hθ hne
  obtain ⟨a, b, h⟩ := exists_presentation hX (by omega) hO
  obtain ⟨s, hs⟩ := exists_generator_ne_one hO h hθ hne
  obtain ⟨B, -⟩ := exists_basis hO h hθ hs
  rw [Module.finrank_eq_card_basis B, card_index, mul_add_one, Nat.add_sub_cancel, mul_left_comm,
    Nat.mul_sub_one]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
