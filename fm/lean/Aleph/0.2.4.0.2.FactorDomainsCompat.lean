import InformationTheory.FactorDomains
import Derivation.Compression

/-!
# Aleph.«0.2.4.0.2.FactorDomainsCompat»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/FactorDomainsCompat.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
This module is not imported from Aleph.lean. It imports pfp Derivation modules. Those modules declare the same Derivation names as Aleph.«0.0.2.3.3.DerivationBasic». The joint environment does not support that load. The declarations in this file stay.
-/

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
