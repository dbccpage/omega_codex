import Gln.Functoriality.Statements.Statements.LanglandsQuotients.FinitePlaces
open NumberField Matrix
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa InIndI IsIrreducibleAdelicSubquotient InducedModuleAdmissible HasDeterminantExponent InfinitePlaceQuotientCondition)
open RamanujanSelberg (GK)
def PosOn {X : Type} [AddCommGroup X] [Module ℂ X] (V : Submodule ℂ X) (B : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ) : Prop :=
  (∀ a ∈ V, ∀ b ∈ V, B a b = conj (B b a)) ∧ ∀ a ∈ V, a ≠ 0 → 0 < (B a a).re
def TensorPeterssonFormExists : Prop := ForAllCuspidalTuples fun K _ _ r m h π => ∀ x : ℝ, (∀ i, HasDeterminantExponent (π i) x) →
  ∃ B : AdelicLeviFunction K m →ₗ⋆[ℂ] AdelicLeviFunction K m →ₗ[ℂ] ℂ, PosOn (finiteVectorTensor π) B ∧
    (∀ y : AdelicLevi K m, (∀ i, y i ∈ StandardMaximalCompactAdelic K _) → ∀ a ∈ finiteVectorTensor π, ∀ b ∈ finiteVectorTensor π, B (rt y a) (rt y b) = B a b) ∧
    AtInfinitePlacesWithProjection fun 𝕜 _ J R => ∀ i (Y : Matrix (Fin (m i)) (Fin (m i)) 𝕜), ∀ a ∈ finiteVectorTensor π, ∀ b ∈ finiteVectorTensor π, ∀ a' b' : AdelicLeviFunction K m,
      (∀ l, HasDerivAt (fun t : ℝ => a (l * Pi.mulSingle i (J _ (matrixExpGL Y t)))) (a' l) 0) →
      (∀ l, HasDerivAt (fun t : ℝ => b (l * Pi.mulSingle i (J _ (matrixExpGL Y t)))) (b' l) 0) →
      B a' b + B a b' = (2 * x * Module.finrank ℝ 𝕜 * RCLike.re Y.trace : ℝ) * B a b
def Form : Prop := ForAllCuspidalTuples fun K _ _ r m h π => ∀ x : ℝ, (∀ i, HasDeterminantExponent (π i) x) →
  ∃ B : Fa K (∑ i, m i) →ₗ⋆[ℂ] Fa K (∑ i, m i) →ₗ[ℂ] ℂ, PosOn (globalInducedModule π) B ∧
    (∀ k ∈ StandardMaximalCompactAdelic K _, ∀ a ∈ globalInducedModule π, ∀ b ∈ globalInducedModule π, B (rt k a) (rt k b) = B a b) ∧
    AtInfinitePlacesWithProjection fun 𝕜 _ J R => ∀ X, ∃ c : ℂ, ∀ a ∈ globalInducedModule π, ∀ b ∈ globalInducedModule π, B (lieDerivativeAlong (J _) X a) b + B a (lieDerivativeAlong (J _) X b) = c * B a b
def InvariantFormImplication : Prop := Grp → SmoothKFiniteClosure₂ → PlaceStructureHolds → InducedModuleBasicProperties → IndSt → TensorPeterssonFormExists → Form
def L4A : Prop := ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ) (π : ∀ i, Cusp K (Fin (m i))) (x : ℝ) V₀ V₁,
  (∀ i, 0 < m i ∧ HasDeterminantExponent (π i) x) → IsIrreducibleAdelicSubquotient V₀ V₁ → (∀ f ∈ V₁, InIndI π f) → ∀ w, InfinitePlaceQuotientCondition π V₀ V₁ w
def AsAny : Prop := SmoothKFiniteClosure₂ → PlaceStructureHolds → InducedModuleBasicProperties → IndSt → InducedModuleAdmissible → Form → InducedArchimedeanParameters → QuotientMapComposition → T4R → T5C → L4A
end InducedModule
