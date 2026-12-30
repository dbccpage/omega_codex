import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Defs

set_option autoImplicit false

namespace ArtinAllFieldsProofs.Dim

open CategoryTheory Limits Matrix

def Bridge : Prop :=
  ∀ N : ℕ, ∃ b0 : ℕ, HomologicalDimensionLE (Gamma3 N) b0

def Lattice : Prop :=
  ∀ (N n ℓ k : ℕ), n ≠ 0 → ℓ.Prime → ¬ ℓ ∣ n → 1 ≤ k →
    HasStabResolution (GL (Fin N) (Localization.Away ((n * ℓ ^ k : ℕ) : ℤ))) N
      (fun H => ∃ f : H →* GL (Fin N) (Localization.Away ((n : ℕ) : ℤ)), Function.Injective f)

def ActionFin : Prop :=
  ∀ (Γ : Type) [Group Γ] (D b0 : ℕ),
    HasStabResolution Γ D (fun H => HomologicalDimensionLEOnAcyclic H b0) → HomologicalDimensionLEOnAcyclic Γ (b0 + D)

def ActionHD : Prop :=
  ∀ (Γ : Type) [Group Γ] (D b0 : ℕ),
    HasStabResolution Γ D (fun H => HomologicalDimensionLE H b0) → HomologicalDimensionLE Γ (b0 + D)

end ArtinAllFieldsProofs.Dim
