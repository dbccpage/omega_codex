import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.Statements

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def SubspaceNotFiniteUnion : Prop :=
  ∀ (k M : Type) [Field k] [Infinite k] [AddCommGroup M] [Module k M] (W : Submodule k M)
    (ι : Type) (s : Finset ι) (U : ι → Submodule k M), (∀ j ∈ s, ¬ W ≤ U j) →
    ∃ w ∈ W, ∀ j ∈ s, w ∉ U j

def FiniteZerosOnLine : Prop :=
  ∀ (k : Type) [Field k] (N : ℕ) (Φ : MvPolynomial (Fin N) k) (x₀ x₁ : Fin N → k),
    MvPolynomial.eval x₀ Φ ≠ 0 → {c : k | MvPolynomial.eval (x₀ + c • x₁) Φ = 0}.Finite

def ExistsCoprimeSection (p : ℕ) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
    ∀ g : ℤ, IsGenus k F g → ∀ G : HDiv k F, 2 * g + 1 ≤ G.deg →
    ∀ (s₀ : F) (E₀ : HDiv k F), s₀ ∈ LSp G → s₀ ≠ 0 → IsDivOf k F s₀ E₀ →
    ∃ (s₁ : F) (E₁ : HDiv k F), s₁ ∈ LSp G ∧ s₁ ≠ 0 ∧ IsDivOf k F s₁ E₁ ∧
      (∀ V, (E₀ + G) V = 0 ∨ (E₁ + G) V = 0) ∧ ∃ P, (E₁ + G) P = 1

def PencilGeneralMemberReduced (p : ℕ) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
    ∀ (G : HDiv k F) (s₀ s₁ : F) (E₀ E₁ : HDiv k F), s₀ ∈ LSp G → s₁ ∈ LSp G → s₀ ≠ 0 → s₁ ≠ 0 →
    IsDivOf k F s₀ E₀ → IsDivOf k F s₁ E₁ → (∀ V, (E₀ + G) V = 0 ∨ (E₁ + G) V = 0) →
    (∃ P, (E₁ + G) P = 1) → ∀ Z : Finset (HPlace k F),
    ∃ T : Finset k, ∀ c : k, c ∉ T → ∃ E : HDiv k F, IsDivOf k F (s₀ + c • s₁) E ∧
      (∀ V, (E + G) V = 0 ∨ (E + G) V = 1) ∧ ∀ V ∈ Z, (E + G) V = 0

end G
end PadicSections
