import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def HeadCharPoly : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommGroup A] [Finite A] (t : A),
    Nat.card (A →* ℂ_[p]ˣ) = Nat.card A ∧
    ∏ᶠ α : A →* ℂ_[p]ˣ, (1 - Polynomial.C ((α t : ℂ_[p])) * Polynomial.X) =
      (1 - Polynomial.X ^ orderOf t) ^ (Nat.card A / orderOf t)

end ArtinAllFieldsProofs.Z.B
