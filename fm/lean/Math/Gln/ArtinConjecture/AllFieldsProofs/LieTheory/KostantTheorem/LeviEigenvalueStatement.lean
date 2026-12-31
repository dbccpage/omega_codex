import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.LeviRelationsStatement
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open KosA KosM

def LeviCasimirHighestWeightEigenvalue : Prop :=
  KosLeviM → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (r a b : ℕ) (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (t : Fin r) (μ : Fin (a + b) → ℤ) (φ : Finset (Fin (r * (a * b))) → V), GlRel (E t) →
    (∀ x, GxM E t x x φ = (μ (Fin.castAdd b x) : ℂ) • φ) → (∀ y, GyM E t y y φ = (μ (Fin.natAdd a y) : ℂ) • φ) →
    (∀ x x', x < x' → GxM E t x x' φ = 0) → (∀ y y', y < y' → GyM E t y y' φ = 0) →
    leviCasimirBlock E t φ = ((cval μ : ℤ) : ℂ) • φ

end ArtinAllFieldsProofs.P3_11
