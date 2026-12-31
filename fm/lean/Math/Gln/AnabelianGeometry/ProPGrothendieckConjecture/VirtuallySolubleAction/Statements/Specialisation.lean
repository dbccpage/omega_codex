import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Derivations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.TensorConstituents

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Kronecker Matrix
section
variable {p : ℕ} [Fact p.Prime] {O V Γ : Type} [Group O] [TopologicalSpace O] [Group V] [TopologicalSpace V] [Group Γ]
def SpecialisesTrivialAlong (j j' : O →* V) (Ψ : Pt p V) : Prop := ∃ Ψ₀ : Pt p V, Continuous Ψ₀ ∧ (∀ φ ∈ BoundedCharacterFunctions p V, φ Ψ = 0 → φ Ψ₀ = 0) ∧ Ψ₀.comp j = 1 ∧ ∀ φ ∈ BoundedCharacterFunctions p O, φ (Ψ₀.comp j') = 0 → φ (Ψ.comp j') = 0
def IsSimpleCocycleCoefficientModule (r : Γ → O → O) (ψ : Pt p O) {n : ℕ} (α : Γ →* Matrix (Fin n) (Fin n) ℂ_[p]) : Prop := Submodule.span ℂ_[p] (Set.range α) = ⊤ ∧ ∀ i j, ∃ c ∈ ContinuousTwistedCocycles ψ, ∃ f : (O → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ g, α g i j = f (c ∘ r g)
end
def TensorAtIndependentPointsSimple : Prop := ForAllGroupsAndSublayers fun p _ _ _ _ _ G _ O => ∀ K ≤ HomologyTrivialStabilizer p G O, ∀ (r : K → O → O) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] (j j' : O →* V) (Ψ : Pt p V) n m (α : K →* Matrix (Fin n) (Fin n) ℂ_[p]) (β : K →* Matrix (Fin m) (Fin m) ℂ_[p]),
  (∀ k y, (r k y).1 = k.1 y) → HasFreeFiniteRankHomology p V → Continuous j → Continuous j' → Continuous Ψ → SpecialisesTrivialAlong j j' Ψ ∨ SpecialisesTrivialAlong j' j Ψ → IsSimpleCocycleCoefficientModule r (Ψ.comp j) α → IsSimpleCocycleCoefficientModule r (Ψ.comp j') β →
  Submodule.span ℂ_[p] (Set.range fun g => α g ⊗ₖ β g) = ⊤ ∧ Submodule.span ℂ_[p] (Set.range fun g => (α g⁻¹)ᵀ ⊗ₖ β g) = ⊤
def ProductStepKilledAlongDirection : Prop := ForAllGroupsAndSublayers fun p _ Q _ _ _ G _ O => ∀ (U U' : Subgroup Q) (h : O ≤ U') (h' : U' ≤ U), ∀ K ≤ HomologyTrivialStabilizer p G O, ∀ S (Ψ : Pt p (U × U')) χ ω A' A (l m : Q → ℂ_[p]), IsPrimeDivisorOfDisc S ∨ S = Set.univ → IsGenericPointOf S Ψ → χ = Ψ.comp (.inr _ _) →
  ω = Ψ.comp ((Subgroup.inclusion (h.trans h')).prod (Subgroup.inclusion h)) → ω ≠ 1 → IsSimpleStep₃ (rs K O) (χ.comp (Subgroup.inclusion h)) A' A → an (rs K O) (TwistedCoboundaries ω) (ContinuousTwistedCocycles ω) ⊆ an (rs K O) A' A → IsZeroExtendedHom U l → IsZeroExtendedHom U m →
  ∃ a b : ℂ_[p], (a ≠ 0 ∨ b ≠ 0) ∧ ∃ D, IsDerivationAlong₅ χ ((a • l + b • m) ∘ (↑)) D ∧ ∀ k ∈ rs K O, D (ts A' A k) = 0
def RU' : Prop := ForAllPointPairsOnDivisor fun p _ _ _ _ G U O ψ χ => ∀ C' C D : Fa p O, IsRationalStableFamily G C' → IsRationalStableFamily G C → IsRationalStableFamily G D → C' ≤ C → HoldsForSimpleQuotients G U C' → HoldsForSimpleQuotients G U C → HoldsForDeepGroups p G O fun N => ∀ S Ψ, IsPrimeDivisorOfDisc S ∨ S = Set.univ → IsGenericPointOf S Ψ →
  (∃ ω : Pt p U, ψ (ω.coprod 1) = 1 ∧ ∀ θ : Pt p O, Continuous θ → ω.coprod θ ∈ S) → ∀ A, IsStableCocycleSubmodule N (ψ Ψ) A → HasUniqueSplitting N (ψ Ψ) (χ Ψ) A (C' (χ Ψ)) (C (χ Ψ)) (D (ψ Ψ * χ Ψ))
def OfS : Prop := GenericPointDerivations₂ → StepsDeterminedByTraces → ProductStepKilledAlongDirection ∧ (TensorAtIndependentPointsSimple → ProductStepKilledAlongDirection → RU')
end ProPGrothendieck.VirtuallySolubleAction
