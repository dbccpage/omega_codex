import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.KummerCoverFamily

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSupportSections

open FunctionFieldLFunctionRoots

def ExOut (p l N a b c d : ℕ) : Prop :=
  (∃ r : ℕ, N = l ^ r) ∧ 0 < a ∧ a < N ∧ 0 < b ∧ b < N ∧ 0 < c ∧ c < N ∧ 0 < d ∧ d < N ∧
  N ∣ l * c ∧
  (∀ i : ℕ, p ^ i * a % N + p ^ i * b % N + p ^ i * c % N + p ^ i * d % N = 2 * N) ∧
  ∀ x ∈ ({a, b, c} : Finset ℕ), ∀ y ∈ ({a, b, c} : Finset ℕ), x ≠ y →
    (∃ i : ℕ, p ^ i * x % N + p ^ i * y % N < N) ∧
    (∃ i : ℕ, N < p ^ i * x % N + p ^ i * y % N) ∧
    ∀ i : ℕ, p ^ i * x % N + p ^ i * y % N ≠ N

def HasNormLtOne (l : ℕ) [Fact l.Prime] (x : EllAdicAlgClosure l) : Prop := ‖x‖ < 1

def Good (l : ℕ) [Fact l.Prime] (io : EllAdicAlgClosure l →+* ℂ) (v : Valuation (EllAdicAlgClosure l) NNReal) (q : ℕ)
    (mu : EllAdicAlgClosure l) : Prop :=
  ‖io mu‖ ^ 2 = (q : ℝ) ^ 2 ∨ (‖io mu‖ ^ 2 = (q : ℝ) ∧ v mu < 1)

def IsGoodCharacterFamily (l : ℕ) [Fact l.Prime] (v : Valuation (EllAdicAlgClosure l) NNReal) {F : Type} [Field F] [Fintype F]
    (ch₀ ch₁ chₜ : MulChar F (EllAdicAlgClosure l)) : Prop :=
  KummerFamilyCharacterData l ch₀ ch₁ chₜ ∧ (∃ r : ℕ, ch₀ ^ (l ^ r) = 1) ∧ (∃ r : ℕ, ch₁ ^ (l ^ r) = 1) ∧
  ch₀ * ch₁ ≠ 1 ∧ ch₀ * chₜ ≠ 1 ∧ ch₁ * chₜ ≠ 1 ∧
  v (jacobiSum ch₀ (ch₁ * chₜ)) < 1 ∧ v (jacobiSum (ch₀ * chₜ) ch₁) < 1 ∧
  v (jacobiSum ch₀ ch₁) < 1 ∧ v (jacobiSum (ch₀ * chₜ)⁻¹ chₜ) < 1 ∧
  v (jacobiSum (ch₁ * chₜ)⁻¹ chₜ) < 1 ∧ v (jacobiSum (ch₀ * ch₁ * chₜ)⁻¹ chₜ) < 1 ∧
  ∃ Z : Set (AlgebraicClosure F), Z.Finite ∧
    ∀ t₀ : AlgebraicClosure F, t₀ ∉ Z → t₀ ≠ 0 → t₀ ≠ 1 → ∀ d : ℕ, 1 ≤ d →
      t₀ ^ (Nat.card F ^ d) = t₀ →
      v (KummerFamilyCharacterSum ch₀ ch₁ chₜ (Nat.card F ^ d) t₀) = 1 ∧
      v (KummerFamilyCharacterSum ch₀⁻¹ ch₁⁻¹ chₜ⁻¹ (Nat.card F ^ d) t₀) = 1

end FiniteSupportSections
end G
end PadicSections
