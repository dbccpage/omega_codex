import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.WeightVectors

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.RestrictedRamification
open scoped Pointwise
section
variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (D : Subgroup G) (σ : G → G)
def PowerFixesPadicHoms : Prop := ∃ n > 0, ∀ (z : D →ₜ* Multiplicative ℤ_[p]) (d d' : D), d'.1 = σ^[n] d → z d' = z d
def FixesPadicHomsModP : Prop := ∀ (z : D →ₜ* Multiplicative ℤ_[p]) (d d' : D), d'.1 = σ d → (p : ℤ_[p]) ∣ (z d').toAdd - (z d).toAdd
def IsInnerOnProPQuotient : Prop := ∃ g : D, ∀ V : OpenNormalSubgroup D, (∃ k, V.toSubgroup.index = p ^ k) → ∀ d d' : D, d'.1 = σ d → d'⁻¹ * (g * d * g⁻¹) ∈ V
end
def ForAllKummerExtensionData (T : ∀ (p : ℕ) [Fact p.Prime] (K M : Type) [Field K] [Field M] [Algebra K M], Prop) : Prop :=
  AA fun p m _ K M _ _ _ _ _ _ _ => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → (∀ x : Ideal (𝓞 M), IsPlaceOver₃ m x → IsPlaceWithInfiniteOrbit m K x) → T p K M
def ForAllSubgroupAutomorphisms (T : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G], Subgroup G → (G → G) → Prop) : Prop := ForAllKummerExtensionData fun p _ K M _ _ _ =>
  ∀ (σ : (M ≃ₐ[K] M) ≃ₜ* (M ≃ₐ[K] M)) (x : Ideal (𝓞 M)) (U : OpenSubgroup (M ≃ₐ[K] M)) D, IsPlaceOver₃ p x → D = U.toSubgroup ⊓ stabilizer _ x → (∀ g, σ g ∈ D ↔ g ∈ D) →
    (∀ g ∈ D, ∀ z : M, z ^ p = 1 → g z = z) → T p _ D σ
def FiniteOrderOnDecompositionGroups : Prop := ForAllSubgroupAutomorphisms fun p _ _ _ _ D σ => PowerFixesPadicHoms p D σ
def InnerOfTrivialModP : Prop := ForAllSubgroupAutomorphisms fun p _ _ _ _ D σ => FixesPadicHomsModP p D σ → IsInnerOnProPQuotient p D σ
def FinitelyManyOuterAutomorphisms : Prop := ForAllKummerExtensionData fun p _ K M _ _ _ => (∀ x : Ideal (𝓞 M), IsPlaceOver₃ p x → ∃ U : OpenSubgroup (M ≃ₐ[K] M), ∀ g ∈ U, g • x = x → ∀ V : OpenNormalSubgroup (M ≃ₐ[K] M), ∃ k, g ^ p ^ k ∈ V) →
  ∃ T : Finset ((M ≃ₐ[K] M) ≃ₜ* (M ≃ₐ[K] M)), ∀ σ : (M ≃ₐ[K] M) ≃ₜ* (M ≃ₐ[K] M), ∃ τ ∈ T, ∃ g, ∀ x, σ x = g * τ x * g⁻¹
def ExistsMemberForOddPrimes : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ AA fun p m _ K M _ _ _ _ _ _ _ => p = q → (∀ x : Ideal (𝓞 M), IsPlaceOver₃ m x → IsPlaceWithInfiniteOrbit m K x) → ¬ ∀ (g : M ≃ₐ[K] M) (V : OpenNormalSubgroup (M ≃ₐ[K] M)), ∃ k, g ^ p ^ k ∈ V
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
