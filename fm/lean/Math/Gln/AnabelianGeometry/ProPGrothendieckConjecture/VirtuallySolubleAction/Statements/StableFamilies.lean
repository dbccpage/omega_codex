import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.DeepGroups

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {O V : Type} [Group O] [TopologicalSpace O] [Group V] [TopologicalSpace V] (N : Set (O → O))
def IsBoundedStableFamily (ψ : Pt p V → Pt p O) (A : Pt p V → Submodule ℂ_[p] (O → ℂ_[p])) : Prop := ∃ s : Set (Pt p V → O → ℂ_[p]), (∀ t ∈ s, ∀ y, (t · y) ∈ BoundedCharacterFunctions p V) ∧ ∀ Ψ : Pt p V, Continuous Ψ → A Ψ = TwistedCoboundaries (ψ Ψ) ⊔ Submodule.span _ ((· Ψ) '' s) ∧ IsStableCocycleSubmodule N (ψ Ψ) (A Ψ)
def HasUniqueSplitting (ψ χ : Pt p O) (A C' C D : Submodule ℂ_[p] (O → ℂ_[p])) : Prop := ∀ (S : (O → ℂ_[p]) →ₗ[ℂ_[p]] (O → ℂ_[p]) →ₗ[ℂ_[p]] O → ℂ_[p]) (E : (O → ℂ_[p]) → Submodule ℂ_[p] (O → ℂ_[p])), (∀ c, E c = D ⊓ if c ∈ C' then TwistedCoboundaries (ψ * χ) else ⊤) →
  (∀ v ∈ A, ∀ c ∈ C, S v c ∈ ContinuousTwistedCocycles (ψ * χ) ∧ (v ∈ TwistedCoboundaries ψ ∨ c ∈ TwistedCoboundaries χ → S v c = 0) ∧ ∀ k ∈ N, S (v ∘ k) (c ∘ k) - S v c ∘ k ∈ E c) → ∀ v ∈ A, ∀ c ∈ C, S v c ∈ E c
end
def YK' : Prop := ForAllGroupsAndSublayers fun p _ Q _ _ _ G _ O => ∀ (W U U' : Subgroup Q) (h₀ : O ≤ W) (h : W ≤ U) (h' : O ≤ U') (K : Subgroup (MulAut Q)) (ω : Pt p (U × U') → Pt p W) (ψ χ : Pt p (U × U') → Pt p O) (A₀ : _ → Submodule ℂ_[p] (W → ℂ_[p]))
  (A C' C D : _ → Submodule ℂ_[p] (O → ℂ_[p])) (n : Fin 4 → ℕ) (F s u : Pt p (U × U') → Prop), K ≤ HomologyTrivialStabilizer p G O ⊓ HomologyTrivialStabilizer p G W → (∀ Ψ, (∀ y, ω Ψ y = Ψ (Subgroup.inclusion h y, 1)) ∧ (∀ y, χ Ψ y = Ψ (1, Subgroup.inclusion h' y)) ∧
    ψ Ψ = (ω Ψ).comp (Subgroup.inclusion h₀) ∧ A Ψ = (A₀ Ψ).map (LinearMap.funLeft _ _ (Subgroup.inclusion h₀)) ∧ (s Ψ ↔ HasInvariantPrimitives (rs ⁅K, K⁆ O) (ψ Ψ) (χ Ψ) (A Ψ) (C' Ψ) (C Ψ) (D Ψ)) ∧ (u Ψ ↔ HasUniqueSplitting (rs ⁅K, K⁆ O) (ψ Ψ) (χ Ψ) (A Ψ) (C' Ψ) (C Ψ) (D Ψ)) ∧
    (F Ψ ↔ ω Ψ ≠ 1 ∧ χ Ψ ≠ 1 ∧ ψ Ψ * χ Ψ ≠ 1 ∧ Module.finrank ℂ_[p] (A₀ Ψ) = n 0 ∧ ∀ i, Module.finrank ℂ_[p] (![C', C, D] i Ψ) = n i.succ)) → IsBoundedStableFamily (rs K W) ω A₀ → IsBoundedStableFamily (rs K O) χ C' → IsBoundedStableFamily (rs K O) χ C → IsBoundedStableFamily (rs K O) (ψ * χ) D → C' ≤ C → HoldsOffThinSet F →
  (HoldsOffThinSet s ∨ HoldsOffThinSet fun Ψ => ¬ s Ψ) ∧ ∀ Ψ : Pt p (U × U'), Continuous Ψ → F Ψ → (u Ψ → ∃ φ ∈ BoundedCharacterFunctions p _, φ Ψ ≠ 0 ∧ ∀ Ψ' : Pt p (U × U'), Continuous Ψ' → φ Ψ' ≠ 0 → u Ψ') ∧ (HoldsOffThinSet s → (∀ S, IsPrimeDivisorOfDisc S → Ψ ∈ S → HoldsOffThinSubset S u) → s Ψ)
end ProPGrothendieck.VirtuallySolubleAction
