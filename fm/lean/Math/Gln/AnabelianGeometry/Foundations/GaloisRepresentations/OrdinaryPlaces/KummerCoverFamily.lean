import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.OddPrimes

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Classical in
def mulCharExtendByZero {F R : Type} [Field F] [CommMonoidWithZero R] (ch : MulChar F R)
    (z : AlgebraicClosure F) : R :=
  if h : ∃ a : F, algebraMap F (AlgebraicClosure F) a = z then ch h.choose else 0

def nmQ (F : Type) [Field F] (Q : ℕ) (y : AlgebraicClosure F) : AlgebraicClosure F :=
  y ^ ((Q - 1) / (Nat.card F - 1))

def KummerFamilyCharacterSum {F R : Type} [Field F] [CommRing R] (ch₀ ch₁ chₜ : MulChar F R) (Q : ℕ)
    (t₀ : AlgebraicClosure F) : R :=
  ∑ᶠ x ∈ {x : AlgebraicClosure F | x ^ Q = x},
    mulCharExtendByZero ch₀ (nmQ F Q x) * mulCharExtendByZero ch₁ (nmQ F Q (x - 1)) * mulCharExtendByZero chₜ (nmQ F Q (x - t₀))

def KummerFamilyCharacterData (l : ℕ) {F R : Type} [Field F] [CommRing R] (ch₀ ch₁ chₜ : MulChar F R) : Prop :=
  chₜ ^ l = 1 ∧ ch₀ ≠ 1 ∧ ch₁ ≠ 1 ∧ chₜ ≠ 1 ∧ ch₀ * ch₁ * chₜ ≠ 1

def IsIntegralRepUnramifiedOffCusps (l : ℕ) [Fact l.Prime] {F E : Type} [Field F] [Field E] [Algebra ℚ_[l] E]
    [TopologicalSpace E] (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E) : Prop :=
  (∀ i j, Continuous fun g => (V g : Matrix (Fin 2) (Fin 2) E) i j) ∧
  (∀ g i j, IsPadicIntIntegral l ((V g : Matrix (Fin 2) (Fin 2) E) i j)) ∧
  ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → ¬ w.valuation (HE.ratFuncVariableInClosure (F := F)) < 1 →
    ¬ w.valuation (HE.ratFuncVariableInClosure (F := F) - 1) < 1 → ¬ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) →
    ∀ g, HE.InertAt g w → V g = 1

def CTrace (l : ℕ) [Fact l.Prime] {F E : Type} [Field F] [Field E] [Algebra ℚ_[l] E]
    (ch₀ ch₁ chₜ : MulChar F (EllAdicAlgClosure l)) (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E) : Prop :=
  ∀ t₀ : AlgebraicClosure F, t₀ ≠ 0 → t₀ ≠ 1 →
  ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
    w.valuation (Polynomial.aeval (HE.ratFuncVariableInClosure (F := F)) (minpoly F t₀)) < 1 →
    ∀ g, HE.FrobAt g w → ∀ m : ℕ, 1 ≤ m →
      j (Matrix.trace ((V g ^ m : Matrix.GeneralLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E)) =
        -KummerFamilyCharacterSum ch₀ ch₁ chₜ (qw w ^ m) t₀

def RankTwoFamilyRepresentation : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (F : Type) [Field F] [Finite F] [CharP F p], l ∣ Nat.card F - 1 →
  ∀ ch₀ ch₁ chₜ : MulChar F (EllAdicAlgClosure l), KummerFamilyCharacterData l ch₀ ch₁ chₜ →
  ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ_[l] E) (_ : FiniteDimensional ℚ_[l] E)
    (_ : TopologicalSpace E) (_ : IsModuleTopology ℚ_[l] E) (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E),
    IsIntegralRepUnramifiedOffCusps l V ∧ CTrace l ch₀ ch₁ chₜ j V

def CharacterSumFrobeniusRoots : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (F : Type) [Field F] [Finite F] [CharP F p], l ∣ Nat.card F - 1 →
  ∀ ch₀ ch₁ chₜ : MulChar F (EllAdicAlgClosure l), KummerFamilyCharacterData l ch₀ ch₁ chₜ →
  ∀ (t₀ : AlgebraicClosure F) (d : ℕ), 1 ≤ d → t₀ ≠ 0 → t₀ ≠ 1 → t₀ ^ (Nat.card F ^ d) = t₀ →
  ∃ α β : EllAdicAlgClosure l, α * β ≠ 0 ∧
    (∀ m : ℕ, 1 ≤ m → -KummerFamilyCharacterSum ch₀ ch₁ chₜ ((Nat.card F ^ d) ^ m) t₀ = α ^ m + β ^ m) ∧
    ((Nat.card F ^ d : ℕ) : EllAdicAlgClosure l) * KummerFamilyCharacterSum ch₀ ch₁ chₜ (Nat.card F ^ d) t₀ =
      α * β * KummerFamilyCharacterSum ch₀⁻¹ ch₁⁻¹ chₜ⁻¹ (Nat.card F ^ d) t₀

end FunctionFieldLFunctionRoots
end G
end PadicSections
