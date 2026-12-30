import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.Defs

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.B
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
def IsoPreservesDecompositionGroups : Prop := AA fun p m _ K M _ _ _ _ _ _ _ => AA fun q m' _ L M' _ _ _ _ _ _ _ => q = p → (∀ x : Ideal (𝓞 M), IsPlaceOver₃ m x → IsPlaceWithInfiniteOrbit m K x) → (∀ y : Ideal (𝓞 M'), IsPlaceOver₃ m' y → IsPlaceWithInfiniteOrbit m' L y) → ∀ σ : (M' ≃ₐ[L] M') ≃ₜ* (M ≃ₐ[K] M),
  (∀ g, cy p K M (σ g) = cy p L M' g) ∧ ∃ s : {y : Ideal (𝓞 M') // IsPlaceOver₃ m' y} ≃ {x : Ideal (𝓞 M) // IsPlaceOver₃ m x}, ∀ y, ((p : 𝓞 M) ∈ (s y).1 ↔ (p : 𝓞 M') ∈ y.1) ∧
    ∀ x, x = s y ↔ ∀ g, σ g • x.1 = x.1 ↔ g • y.1 = y.1
def MM : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ AA fun p m _ K M _ _ _ _ _ _ _ => p = q → ∃ x : Ideal (𝓞 M), IsPlaceOver₃ m x ∧ ¬ IsPlaceWithInfiniteOrbit m K x
end ProPGrothendieck.RestrictedRamification.B
