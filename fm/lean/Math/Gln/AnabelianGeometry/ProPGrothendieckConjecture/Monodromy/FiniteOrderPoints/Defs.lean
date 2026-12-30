import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CohomologyStatements

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.S
open ProPGrothendieck.IR
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {h : ℕ} (τ : V →* Multiplicative (Fin h → ℤ_[p])) (ψ : V →* ℂ_[p]) (k : V → V)
def DiscFiniteOrderPoints : Set (V →* ℂ_[p]) := {ψ | ∃ n : ℕ, ∀ y, (∀ i, (p : ℤ_[p]) ^ n ∣ (τ y).toAdd i) → ψ y = 1}
def HasSingleRootOnClasses (a : ℂ_[p]) : Prop := ψ ∘ k = ψ ∧ ∀ c ∈ ContinuousTwistedCocycles ψ, ∃ n, (fun d => d ∘ k - a • d)^[n] c ∈ TwistedCoboundaries ψ
def tz : ℂ_[p] := LinearMap.trace _ _ (Classical.epsilon (IsActionOnCohomology ψ k))
variable {G : Type} [Group G] (κ : G →* MulAut V)
def IsScalarOnSimpleParts (g : G) (a : ℂ_[p]) : Prop := ψ ∘ κ g = ψ ∧ ∀ g', ψ ∘ κ g' = ψ → tz ψ (κ (g * g')) = a * tz ψ (κ g')
end
def ForAllCocycleRankDiscs (R : ∀ (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V] (h : ℕ), (V →* Multiplicative (Fin h → ℤ_[p])) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
  (h r : ℕ) (τ : V →* Multiplicative (Fin h → ℤ_[p])) (x : Fin (r + 2) → V), p ≠ 2 → 13 ≤ h → r ≠ 0 → Continuous τ → Function.Surjective τ → Dense (Subgroup.closure (Set.range x) : Set V) → (∀ ψ ∈ DiscFiniteOrderPoints τ, Module.finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = if ψ = 1 then r + 2 else r + 1) → R p V h τ
def LF : Prop := ForAllCocycleRankDiscs fun p _ V _ _ _ τ => ∀ (k : MulAut V) (c : ℤ_[p]ˣ), Continuous k → (∀ y, τ y = 1 → τ (k y) = 1) → HasSingleRootOnClasses 1 k (algebraMap ℚ_[p] ℂ_[p] c.1) → (∀ ψ ∈ DiscFiniteOrderPoints τ, ∃ m ≠ 0, ∃ a, HasSingleRootOnClasses ψ ⇑(k ^ m) a) → IsOfFinOrder c
def ClosedMatrixGroupDescendingChain : Prop := ∀ (p h : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [CompactSpace G] (π : G →* Matrix (Fin h) (Fin h) ℤ_[p]) (𝒮 : Set (Subgroup G)), Continuous π → 𝒮.Nonempty → (∀ S ∈ 𝒮, IsClosed (S : Set G)) →
  ∃ S ∈ 𝒮, ∀ S' ∈ 𝒮, S' ≤ S → ∀ g ∈ S, ∃ m ≠ 0, ∃ g' ∈ S', π (g ^ m) = π g'
def S2 : Prop := ForAllCocycleRankDiscs fun p _ V _ _ _ τ => ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (κ : G →* MulAut V), ∀ J ≠ 0, (Continuous fun z : G × V => κ z.1 z.2) → (∀ g y, τ y = 1 → τ (κ g y) = 1) →
  (∀ T : Finset (V →* ℂ_[p]), ↑T ⊆ DiscFiniteOrderPoints τ → ∃ (g : G) (c : ℤ_[p]ˣ), ¬ IsOfFinOrder c ∧ IsScalarOnSimpleParts 1 κ g (algebraMap ℚ_[p] ℂ_[p] c.1) ∧ ∀ ψ ∈ T, ∃ a, IsScalarOnSimpleParts ψ κ g a) → ∃ ψ ∈ DiscFiniteOrderPoints τ, ψ ≠ 1 ∧ ∃ g, τ ∘ κ g = τ ∧ ∀ a : ℂ_[p], ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ κ (g ^ J) - a • c ∉ TwistedCoboundaries ψ
def OfS : Prop := LF → ClosedMatrixGroupDescendingChain → S2
end ProPGrothendieck.MonodromyTensorLemmas.S
