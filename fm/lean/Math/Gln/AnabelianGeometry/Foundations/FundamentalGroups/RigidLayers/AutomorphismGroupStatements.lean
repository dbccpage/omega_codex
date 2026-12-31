import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.Filtration

namespace PadicSections
namespace G

section
variable {E ι : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def IsCuspPreservingAut (de : E) (c : ι → E) (ka : E ≃ₜ* E) : Prop :=
  (∀ x, ka x * x⁻¹ ∈ LfJ de) ∧
  (∀ i, ∃ h ∈ LfJ de, ka '' LfZ (c i) = (fun z => h * z * h⁻¹) '' LfZ (c i)) ∧
  ∀ x ∈ LfJ de, ka x * x⁻¹ ∈ ClosedLowerCentralSeries de 1

def IsTrivialModCentralSeries (de : E) (k : ℕ) (ka : E ≃ₜ* E) : Prop :=
  ∀ x, ka x * x⁻¹ ∈ ClosedLowerCentralSeries de k

def IsConjTrivialModCentralSeries (de : E) (c : ι → E) (j : ℕ) (ka : E ≃ₜ* E) : Prop :=
  IsCuspPreservingAut de c ka ∧ ∃ h ∈ LfJ de, ∀ x, h * ka x * h⁻¹ * x⁻¹ ∈ ClosedLowerCentralSeries de j

def AugmentationCommutatorSubgroup (de : E) (k : ℕ) : Subgroup E :=
  (⁅(⊤ : Subgroup E), ClosedLowerCentralSeries de k⁆ ⊔ ClosedLowerCentralSeries de (k + 1)).topologicalClosure

def GradedCentralizerTrivial (de : E) (c : ι → E) : Prop :=
  (∀ k, ∀ h ∈ ClosedLowerCentralSeries de k, (∀ x : E, h * x * h⁻¹ * x⁻¹ ∈ ClosedLowerCentralSeries de (k + 1)) → h ∈ ClosedLowerCentralSeries de (k + 1)) ∧
  ∀ k i, ∀ h ∈ ClosedLowerCentralSeries de k, h * c i * h⁻¹ * (c i)⁻¹ ∈ ClosedLowerCentralSeries de (k + 1) → h ∈ ClosedLowerCentralSeries de (k + 1)

def CuspAutConjTrivialModCommutator (de : E) (c : ι → E) : Prop :=
  ∀ ka, IsCuspPreservingAut de c ka → IsConjTrivialModCentralSeries de c 1 ka

def GradedAutCocycleProperties (de : E) (c : ι → E) : Prop :=
  (∀ j, 1 ≤ j → ∀ ka, IsCuspPreservingAut de c ka → IsTrivialModCentralSeries de j ka → ka de * de⁻¹ ∈ AugmentationCommutatorSubgroup de j) ∧
  (∀ j, 1 ≤ j → ∀ ka ka', IsCuspPreservingAut de c ka → IsTrivialModCentralSeries de j ka → IsCuspPreservingAut de c ka' → IsTrivialModCentralSeries de j ka' →
    (ka (ka' de) * de⁻¹) * (ka de * de⁻¹ * (ka' de * de⁻¹))⁻¹ ∈ ClosedLowerCentralSeries de (j + 1)) ∧
  (∀ j, 1 ≤ j → ∀ ka, IsCuspPreservingAut de c ka → IsTrivialModCentralSeries de j ka → ka de * de⁻¹ ∈ ClosedLowerCentralSeries de (j + 1) →
    IsConjTrivialModCentralSeries de c (j + 1) ka) ∧
  (∀ j, 1 ≤ j → ∀ m ∈ AugmentationCommutatorSubgroup de j, ∃ ka, IsCuspPreservingAut de c ka ∧ IsTrivialModCentralSeries de j ka ∧
    ka de * de⁻¹ * m⁻¹ ∈ ClosedLowerCentralSeries de (j + 1))

def CuspAutFiltrationTheorem (de : E) (c : ι → E) : Prop := GradedCentralizerTrivial de c ∧ CuspAutConjTrivialModCommutator de c ∧ GradedAutCocycleProperties de c

end

end G
end PadicSections
