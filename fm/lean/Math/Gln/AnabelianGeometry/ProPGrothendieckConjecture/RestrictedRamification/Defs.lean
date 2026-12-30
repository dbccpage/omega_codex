import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.FrobeniusElements

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction
open scoped Pointwise
section
variable (p m : ℕ) (K M N : Type) [Field K] [Field M] [Field N] [Algebra K M] [Algebra M N]
def ContinuousCharactersModN (n : ℕ) (G : Type) [Group G] [TopologicalSpace G] : Set (G →* Multiplicative (ZMod n)) := {φ | IsOpen (φ.ker : Set G)}
def IsUnramifiedOutsideWithRoot : Prop := (∃ ζ : M, IsPrimitiveRoot ζ p) ∧ (∀ q : Ideal (𝓞 M), q.IsMaximal → (m : 𝓞 M) ∉ q → q.inertia (M ≃ₐ[K] M) = ⊥) ∧
  ∀ φ ∈ ContinuousCharactersModN p (N ≃ₐ[M] N), (∀ q : Ideal (𝓞 N), q.IsMaximal → (m : 𝓞 N) ∉ q → q.inertia (N ≃ₐ[M] N) ≤ φ.ker) → φ = 1
def CyclotomicKernel : Subgroup (M ≃ₐ[K] M) := ⨅ z ∈ {z : M | ∃ k, z ^ p ^ k = 1}, stabilizer _ z
variable {M}
def IsPlaceOver₃ (x : Ideal (𝓞 M)) : Prop := x.IsMaximal ∧ (m : 𝓞 M) ∈ x
def IsPlaceWithInfiniteOrbit (x : Ideal (𝓞 M)) : Prop := IsPlaceOver₃ m x ∧ (orbit (M ≃ₐ[K] M) x).Infinite
end
def AA (T : ∀ (p _ : ℕ) [Fact p.Prime] (K M N : Type) [Field K] [Field M] [Field N] [Algebra K M] [Algebra M N] [Algebra K N], Prop) : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (K M N : Type) [Field K] [NumberField K] [Field M] [Field N] [Algebra K M] [Algebra M N] [Algebra K N] [IsScalarTower K M N] [IsAlgClosure K N] [IsGalois K M],
    p ≠ 2 → p ∣ m → m ≠ 0 → IsUnramifiedOutsideWithRoot p m K M N → T p m K M N
def DecompositionGroupsMeetPrimeToP : Prop := AA fun p m _ K M _ _ _ _ _ _ _ => ∀ x x' : Ideal (𝓞 M), IsPlaceWithInfiniteOrbit m K x → IsPlaceWithInfiniteOrbit m K x' → x ≠ x' → ∀ g ∈ CyclotomicKernel p K M, g • x = x → g • x' = x' →
  ∀ V : OpenNormalSubgroup (M ≃ₐ[K] M), ∃ n, ¬ p ∣ n ∧ g ^ n ∈ V
def CompletionsNoCyclicDegreeP : Prop := AA fun p m _ K M N _ _ _ _ _ _ => ∀ w : Ideal (𝓞 N), w.IsMaximal → IsPlaceWithInfiniteOrbit m K (w.comap (algebraMap (𝓞 M) (𝓞 N))) → ContinuousCharactersModN p (stabilizer (N ≃ₐ[M] N) w) = {1}
def RestrictedExtensionExists : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ AA fun p m _ K M _ _ _ _ _ _ _ => p = q → ∀ x : Ideal (𝓞 M), ¬ IsPlaceWithInfiniteOrbit m K x
end ProPGrothendieck.RestrictedRamification
