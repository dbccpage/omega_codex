import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.Defs


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.S
open ProPGrothendieck.IR
open scoped Classical

def ForAllCocycleRankDiscsAtEveryPrime (R : ∀ (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V] (h : ℕ), (V →* Multiplicative (Fin h → ℤ_[p])) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
  (h r : ℕ) (τ : V →* Multiplicative (Fin h → ℤ_[p])) (x : Fin (r + 2) → V), 2 ≤ p → 13 ≤ h → r ≠ 0 → Continuous τ → Function.Surjective τ → Dense (Subgroup.closure (Set.range x) : Set V) → (∀ ψ ∈ DiscFiniteOrderPoints τ, Module.finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = if ψ = 1 then r + 2 else r + 1) → R p V h τ

def LFAtEveryPrime : Prop := ForAllCocycleRankDiscsAtEveryPrime fun p _ V _ _ _ τ => ∀ (k : MulAut V) (c : ℤ_[p]ˣ), Continuous k → (∀ y, τ y = 1 → τ (k y) = 1) → HasSingleRootOnClasses 1 k (algebraMap ℚ_[p] ℂ_[p] c.1) → (∀ ψ ∈ DiscFiniteOrderPoints τ, ∃ m ≠ 0, ∃ a, HasSingleRootOnClasses ψ ⇑(k ^ m) a) → IsOfFinOrder c

def S2AtEveryPrime : Prop := ForAllCocycleRankDiscsAtEveryPrime fun p _ V _ _ _ τ => ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (κ : G →* MulAut V), ∀ J ≠ 0, (Continuous fun z : G × V => κ z.1 z.2) → (∀ g y, τ y = 1 → τ (κ g y) = 1) →
  (∀ T : Finset (V →* ℂ_[p]), ↑T ⊆ DiscFiniteOrderPoints τ → ∃ (g : G) (c : ℤ_[p]ˣ), ¬ IsOfFinOrder c ∧ IsScalarOnSimpleParts 1 κ g (algebraMap ℚ_[p] ℂ_[p] c.1) ∧ ∀ ψ ∈ T, ∃ a, IsScalarOnSimpleParts ψ κ g a) → ∃ ψ ∈ DiscFiniteOrderPoints τ, ψ ≠ 1 ∧ ∃ g, τ ∘ κ g = τ ∧ ∀ a : ℂ_[p], ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ κ (g ^ J) - a • c ∉ TwistedCoboundaries ψ

end ProPGrothendieck.MonodromyTensorLemmas.S
