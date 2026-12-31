import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.ProjectionDerivative
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.RootOfUnityValues
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.SeriesUniqueness
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.LevelCoefficients

noncomputable section
namespace PadicSections
namespace G
namespace Kal
open Matrix Polynomial
variable {l : ℕ} [Fact l.Prime] {g : ℕ}
variable {G G₀ : Type} [Group G] [TopologicalSpace G] [Group G₀] [TopologicalSpace G₀] {ι : Type} [Fintype ι] [DecidableEq ι]
def IsSaturatedStableSubmodule₂ (D : FoxMatrixLiftData l g G G₀) (H : Subgroup G) (r : H →* Matrix ι ι ℤ_[l]) (φ : T0 l g →+ (ι → ℤ_[l])) (ψ : Tor l (T0 l g))
    (S : Submodule (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])) (J g → BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]))) : Prop :=
  FoxMatrixSubmoduleCondition D H r φ ψ S ∧ ∀ (f : BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])) (m : J g → BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])), f ≠ 0 → f • m ∈ S → m ∈ S
def SaturatedQuotientAuxiliary : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (ι : Type) [Fintype ι] [DecidableEq ι]
    H r (φ : T0 l g →+ (ι → ℤ_[l])) ψ, IsStableCosetProjection D H r φ ψ → (∃ s, pb φ ψ s ≠ 1) → ∀ S, IsSaturatedStableSubmodule₂ D H r φ ψ S → ∀ n, Module.finrank (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])) S = n →
  ∃ (σ : (Fin n → J g) → _) (u : _), σ ≠ 0 ∧ IsSparseTorsionSet 2 {s | ∀ K, (σ K).1 s = 0} ∧ PrimitiveMinorVectorCocycle D H r φ ψ σ u ∧ ∀ K j, (fun i => σ (Function.update K j i)) ∈ S
def SaturatedLineOverOriginProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (ι : Type) [Fintype ι] [DecidableEq ι]
    H r (φ : T0 l g →+ (ι → ℤ_[l])) ψ, IsStableCosetProjection D H r φ ψ → Function.Injective φ → ∀ S, IsSaturatedStableSubmodule₂ D H r φ ψ S → (∀ m ∈ S, IsInDotProductKernel φ ψ m) →
  Module.finrank (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])) S = 1 ∨ ∀ m, IsInDotProductKernel φ ψ m → m ∈ S
def SaturatedNoStableLineOverHyperplane : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (ι : Type) [Fintype ι] [DecidableEq ι]
    H r (φ : T0 l g →+ (ι → ℤ_[l])) ψ, IsStableCosetProjection D H r φ ψ → ψ = 1 → Function.Surjective φ → Fintype.card ι + 1 = 2 * g → ∀ S, IsSaturatedStableSubmodule₂ D H r φ ψ S → (∀ m ∈ S, IsInDotProductKernel φ ψ m) →
  Module.finrank (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])) S ≠ 2
def SaturatedInvariantQuotientProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (H : Subgroup G), IsOpen (H : Set G) → ∀ S, IsSaturatedStableSubmodule₂ D H (D.ρ.comp H.subtype) (AddMonoidHom.id _) 1 S →
  (∀ m ∈ S, IsInDotProductKernel (AddMonoidHom.id _) 1 m) ∨ S = ⊤
def SaturationOfHypotheses : Prop := BoundedFunctionsClosedAddMul → AdditiveGroupProposition → LeadingFormsNoZeroDivisors → LatticeBoundedFunctionSecondProperty → FirstStepStatement → SaturatedQuotientAuxiliary
def SaturatedLineOverOriginReduction : Prop := AdditiveGroupProposition → LeadingFormsNoZeroDivisors → SaturatedQuotientAuxiliary → LinearFamiliesDecomposableVectors → AuxiliaryStatementTwentyOne → OrderOneZeroAtOrigin → SaturatedLineOverOriginProperty
def SaturatedNoStableLineReduction : Prop := WeilWeightProperties → AdditiveGroupProposition → ConditionAtPrimeL → LeadingFormsNoZeroDivisors → UniqueBoundedSeries → SaturatedQuotientAuxiliary → WeightOrderFormula → LinearFamiliesDecomposableVectors → AuxiliaryStatementTwentyOne → OrderOneZeroAtOrigin → SaturatedNoStableLineOverHyperplane
def SaturatedInvariantQuotientReduction : Prop := AdditiveGroupProposition → ConditionAtPrimeL → LeadingFormsNoZeroDivisors → AuxiliaryStatementEighteen → PrimitiveVectorBasisCompletion → SaturatedQuotientAuxiliary → EigenfunctionVanishesOnHyperplane → SaturatedLineOverOriginProperty → SaturatedNoStableLineOverHyperplane → SaturatedInvariantQuotientProperty
end Kal
end G
end PadicSections
