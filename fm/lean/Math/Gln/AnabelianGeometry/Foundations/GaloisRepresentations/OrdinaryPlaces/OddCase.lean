import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.NonOrdinaryPlaceStatement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.KummerCoverFamily

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def LiesOverZeroOneInfinity {F : Type} [Field F] (w : ValuationSubring (HE.Cl (RatFunc F))) : Prop :=
  w.valuation (HE.ratFuncVariableInClosure (F := F)) < 1 ∨ w.valuation (HE.ratFuncVariableInClosure (F := F) - 1) < 1 ∨
    1 < w.valuation (HE.ratFuncVariableInClosure (F := F))

def LiesOverClosedPoint {F : Type} [Field F] (t₀ : AlgebraicClosure F)
    (w : ValuationSubring (HE.Cl (RatFunc F))) : Prop :=
  w.valuation (Polynomial.aeval (HE.ratFuncVariableInClosure (F := F)) (minpoly F t₀)) < 1

def RankTwoCharpolyDiscriminant {C E : Type} [Field C] [Field E]
    (V : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E) (g : HE.GK C) : E :=
  Matrix.trace (V g : Matrix (Fin 2) (Fin 2) E) ^ 2 - 4 * Matrix.det (V g : Matrix (Fin 2) (Fin 2) E)

def COneMod (l : ℕ) [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    (V : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E) (g : HE.GK C) : Prop :=
  ∀ i k, InPowMulIntegralClosure l 3 ((V g : Matrix (Fin 2) (Fin 2) E) i k - (1 : Matrix (Fin 2) (Fin 2) E) i k)

def InertiaPartTrivialOfDiscNeZero : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (F : Type) [Field F] [Finite F] [CharP F p]
    (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    [TopologicalSpace E] [IsModuleTopology ℚ_[l] E]
    (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E), IsIntegralRepUnramifiedOffCusps l V →
  ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
    (∃ ta, HE.InertAt ta w ∧ RankTwoCharpolyDiscriminant V ta ≠ 0) →
    ∀ g, HE.InertAt g w → COneMod l V g → V g = 1

def ModCubeFieldOrdinarity : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ v : Valuation (EllAdicAlgClosure l) NNReal, v (p : EllAdicAlgClosure l) < 1 →
  ∀ (F : Type) [Field F] [Finite F] [CharP F p]
    (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E),
    (∀ i k, Continuous fun g => (V g : Matrix (Fin 2) (Fin 2) E) i k) →
    (∀ g i k, IsPadicIntIntegral l ((V g : Matrix (Fin 2) (Fin 2) E) i k)) →
    (∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → ∀ g, HE.InertAt g w →
      COneMod l V g → V g = 1) →
  ∀ t₀ t₁ : AlgebraicClosure F, t₀ ≠ 0 → t₀ ≠ 1 → t₁ ≠ 0 → t₁ ≠ 1 →
    minpoly F t₀ ≠ minpoly F t₁ →
    (∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → (LiesOverClosedPoint t₀ w ∨ LiesOverClosedPoint t₁ w) →
      ∀ g, HE.InertAt g w → V g = 1) →
    (∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → LiesOverClosedPoint t₀ w → ¬ OrdAt l v j V w) →
    (∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → LiesOverClosedPoint t₁ w → OrdAt l v j V w) →
    NonOrdinaryPlaceRepresentation l p v

def ExistsFrobeniusEveryPlace : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (w : ValuationSubring (HE.Cl (RatFunc F))), w ≠ ⊤ →
    ∃ g, HE.FrobAt g w

def OddCharacteristicFamilyData : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ v : Valuation (EllAdicAlgClosure 2) NNReal, v (p : EllAdicAlgClosure 2) < 1 →
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p), 2 ∣ Nat.card F - 1 ∧
  ∃ ch₀ ch₁ chₜ : MulChar F (EllAdicAlgClosure 2), KummerFamilyCharacterData 2 ch₀ ch₁ chₜ ∧
    (∀ (E : Type) [Field E] [Algebra ℚ_[2] E] [FiniteDimensional ℚ_[2] E]
      [TopologicalSpace E] [IsModuleTopology ℚ_[2] E] (j : E →ₐ[ℚ_[2]] EllAdicAlgClosure 2)
      (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E),
      IsIntegralRepUnramifiedOffCusps 2 V → CTrace 2 ch₀ ch₁ chₜ j V →
      ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → LiesOverZeroOneInfinity w →
        ∃ ta, HE.InertAt ta w ∧ RankTwoCharpolyDiscriminant V ta ≠ 0) ∧
  ∃ t₀ t₁ : AlgebraicClosure F, t₀ ≠ 0 ∧ t₀ ≠ 1 ∧ t₁ ≠ 0 ∧ t₁ ≠ 1 ∧
    minpoly F t₀ ≠ minpoly F t₁ ∧
    (∀ d : ℕ, 1 ≤ d → t₀ ^ (Nat.card F ^ d) = t₀ →
      v (KummerFamilyCharacterSum ch₀ ch₁ chₜ (Nat.card F ^ d) t₀ * KummerFamilyCharacterSum ch₀⁻¹ ch₁⁻¹ chₜ⁻¹ (Nat.card F ^ d) t₀) ≠ 1) ∧
    (∀ d : ℕ, 1 ≤ d → t₁ ^ (Nat.card F ^ d) = t₁ →
      v (KummerFamilyCharacterSum ch₀ ch₁ chₜ (Nat.card F ^ d) t₁ * KummerFamilyCharacterSum ch₀⁻¹ ch₁⁻¹ chₜ⁻¹ (Nat.card F ^ d) t₁) = 1)

end FunctionFieldLFunctionRoots
end G
end PadicSections
