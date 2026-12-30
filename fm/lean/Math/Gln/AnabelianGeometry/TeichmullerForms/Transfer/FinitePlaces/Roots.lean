import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch

class HasAllRoots (B : Type) [CommRing B] : Prop extends IsDomain B, CharZero B where
  isIntegrallyClosed : IsIntegrallyClosed B
  exists_root : ∀ (b : B) (n : ℕ), 0 < n → ∃ c, c ^ n = b

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
