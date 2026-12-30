import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.SubnormalSubgroups.Defs

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.E
open NumberField Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
def IsClosedProP (p : ℕ) {G : Type} [Group G] [TopologicalSpace G] (Z : Subgroup G) : Prop := IsClosed (Z : Set G) ∧ ∀ g ∈ Z, ∀ V : OpenNormalSubgroup G, ∃ k, g ^ p ^ k ∈ V
def FgProPNotFibre : Prop := AA fun p _ _ K M _ _ _ _ _ _ _ => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ (A : Subgroup (M ≃ₐ[K] M)) (c : Multiplicative ℤ_[p] →ₜ* (M ≃ₐ[K] M)), IsClosedProP p A → G.IsClosedFinitelyGenerated A → ¬ A ≤ CyclotomicKernel p K M →
  (∀ t, c t ∈ Subgroup.normalizer (A : Set (M ≃ₐ[K] M))) → ∃ t ≠ 1, c t ∈ A
def SolubleProPDichotomy : Prop := AA fun p m _ K M _ _ _ _ _ _ _ => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → (∀ x : Ideal (𝓞 M), IsPlaceOver₃ m x → IsPlaceWithInfiniteOrbit m K x) → ∀ Z : Subgroup (M ≃ₐ[K] M), IsClosedProP p Z → Group.IsSolvable Z → ¬ Z ≤ CyclotomicKernel p K M →
  (∃ g, Z = (Subgroup.zpowers g).topologicalClosure) ∨ ∃ x : Ideal (𝓞 M), IsPlaceOver₃ m x ∧ (p : 𝓞 M) ∉ x ∧ Z ≤ MulAction.stabilizer _ x
end ProPGrothendieck.RestrictedRamification.E
