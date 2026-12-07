import OmegaCodexEschaton.FactorDomains
import Derivation.Compression

set_option autoImplicit false
namespace OmegaCodexEschaton.FactorDomainsCompat

open OmegaCodexEschaton.FactorDomains

theorem list_criterion (D : List Nat) (p f : Nat → Nat) :
    Compression.FactorsOn D p f ↔ Compression.FiberConstant D p f :=
  list_factor_iff D p f 0

theorem list_uniqueness (D : List Nat) (p f F G : Nat → Nat)
    (hF : ∀ x, x ∈ D → F (p x) = f x) (hG : ∀ x, x ∈ D → G (p x) = f x) :
    ∀ x, x ∈ D → F (p x) = G (p x) :=
  factor_unique_on_image D p f F G hF hG

theorem off_image_control :
    ∃ (D : List Nat) (p f F G : Nat → Nat),
      (∀ x, x ∈ D → F (p x) = f x) ∧ (∀ x, x ∈ D → G (p x) = f x) ∧ F ≠ G :=
  factor_not_unique_off_image

#print axioms list_criterion
#print axioms list_uniqueness
#print axioms off_image_control

end OmegaCodexEschaton.FactorDomainsCompat
