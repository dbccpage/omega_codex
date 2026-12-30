import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

def HhpBody (l p : ℕ) [Fact l.Prime] (PP : ValuationSubring (AlgebraicClosure ℚ)) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p) (C : Type) (_ : Field C)
    (_ : Algebra (RatFunc F) C), FiniteDimensional (RatFunc F) C ∧ IsGalois (RatFunc F) C ∧
  ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ_[l] E) (_ : FiniteDimensional ℚ_[l] E)
    (_ : TopologicalSpace E) (_ : IsModuleTopology ℚ_[l] E)
    (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (V : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E), HE.Unram V ∧
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((V g : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j)) ∧
    ∀ w : ValuationSubring (HE.Cl C), w ≠ ⊤ → ∀ g, HE.FrobAt g w →
      (w.valuation (algebraMap (RatFunc F) (HE.Cl C) RatFunc.X) < 1 → HE.IsAlgebraicIntegralAt ι PP (HE.tau V g)) ∧
      (1 < w.valuation (algebraMap (RatFunc F) (HE.Cl C) RatFunc.X) → ¬ HE.IsAlgebraicIntegralAt ι PP (HE.tau V g))

def ArtinSchreierFamilyAtPrimes (l p : ℕ) [Fact l.Prime] : Prop :=
  ∀ (PP : ValuationSubring (AlgebraicClosure ℚ)), PP.valuation (p : AlgebraicClosure ℚ) < 1 →
    HhpBody l p PP

def ArtinSchreierFamilyOddPrime : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → p ≠ 2 → l ≠ p → ArtinSchreierFamilyAtPrimes l p

def ArtinSchreierFamilyCharTwo : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ArtinSchreierFamilyAtPrimes l 2

theorem iff_at : UnramifiedRankTwoRepExists ↔ ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p → ArtinSchreierFamilyAtPrimes l p :=
  Iff.rfl

theorem of_odd_two (h1 : ArtinSchreierFamilyOddPrime) (h2 : ArtinSchreierFamilyCharTwo) : UnramifiedRankTwoRepExists := by
  rw [iff_at]
  intro l p _ hp hlp
  by_cases h : p = 2
  · subst h; exact h2 l hlp
  · exact h1 l p hp h hlp

end G
end PadicSections
