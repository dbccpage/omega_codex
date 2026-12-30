import Gln.Functoriality.Statements.Statements.LanglandsQuotients.InducedIrreducible
open Matrix
noncomputable section
namespace LanglandsQuotient
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def IsGKSubmodule (N : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) : Prop :=
  ∀ f ∈ N, (∀ k ∈ AutomorphicRepresentation.UnitaryMatrices n 𝕜, AutomorphicRepresentation.rt k f ∈ N) ∧ ∀ X, RamanujanSelberg.lie (.id _) X f ∈ N
def OneQuot (M : Set (GL (Fin n) 𝕜 → ℂ)) : Prop := ∃ R : Submodule ℂ (GL (Fin n) 𝕜 → ℂ), (R : Set _) ⊂ M ∧ IsGKSubmodule R ∧
  ∀ N : Submodule ℂ (GL (Fin n) 𝕜 → ℂ), (N : Set _) ⊂ M → IsGKSubmodule N → N ≤ R
def IsQuot (M' M : Set (GL (Fin n) 𝕜 → ℂ)) : Prop := ∃ T : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] (GL (Fin n) 𝕜 → ℂ), T '' M' = M ∧
  ∀ f ∈ M', (∀ k ∈ AutomorphicRepresentation.UnitaryMatrices n 𝕜, T (AutomorphicRepresentation.rt k f) = AutomorphicRepresentation.rt k (T f)) ∧ ∀ X, T (RamanujanSelberg.lie (.id _) X f) = RamanujanSelberg.lie (.id _) X (T f)
def StdReal (C : Cond) : Prop := ∀ (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (n : ℕ)
  (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) (M : Set (GL (Fin n) ℝ → ℂ)),
  NumberField.ComplexEmbedding.IsReal τ → C a → ArchimedeanLanglandsParameter.IsRealParameterOf (· = M) a →
  OneQuot M ∧ ∀ M', ArchimedeanLanglandsParameter.IsRealParameterOf (· = M') a → IsQuot M' M
def StdComplex : Prop := ∀ (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (n : ℕ)
  (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) (M : Set (GL (Fin n) ℂ → ℂ)),
  ¬ NumberField.ComplexEmbedding.IsReal τ → ArchimedeanLanglandsParameter.IsComplexParameterOf (· = M) a →
  OneQuot M ∧ ∀ M', ArchimedeanLanglandsParameter.IsComplexParameterOf (· = M') a → IsQuot M' M
def StdMultFree : Prop := StdComplex ∧ StdReal MultFree
def StdAll : Prop := StdComplex ∧ StdReal fun _ => True
end LanglandsQuotient
