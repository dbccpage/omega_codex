import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace EigenvalueRatioUnit

variable {K E : Type} [Field K] [Field E]

def placeDegreeLog (q : ℕ) (s : ValuationSubring K) : ℕ := Nat.log q (Nat.card (IsLocalRing.ResidueField s))

open Classical in
def trF {n : ℕ} (R : HE.GK K →* Matrix.GeneralLinearGroup (Fin n) E) (s : ValuationSubring K) (k : ℕ) : E :=
  if h : ∃ w : ValuationSubring (HE.Cl K), w ≠ ⊤ ∧ HE.below w = s ∧ ∃ g, HE.FrobAt g w then
    Matrix.trace ((R (Classical.choose (Classical.choose_spec h).2.2)⁻¹ : Matrix (Fin n) (Fin n) E) ^ k)
  else 0

def LFunctionRationalOffFinite : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E],
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (n : ℕ) (R : HE.GK K →* Matrix.GeneralLinearGroup (Fin n) E),
    (∀ i j, Continuous fun g => (R g : Matrix (Fin n) (Fin n) E) i j) →
    (∀ g i j, HR.IsIntegralOverPadicInt l ((R g : Matrix (Fin n) (Fin n) E) i j)) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((R g : Matrix (Fin n) (Fin n) E) i j - (1 : Matrix (Fin n) (Fin n) E) i j)) →
  ∀ S : Set (ValuationSubring K), S.Finite → (⊤ : ValuationSubring K) ∉ S → 3 ≤ S.ncard →
    (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S → ∀ g, HE.InertAt g s → R g = 1) →
    ∃ A₁ A₂ : Multiset (AlgebraicClosure E),
      (∀ j : ℕ, 1 ≤ j →
        {s : ValuationSubring K | s ≠ ⊤ ∧ s ∉ S ∧ placeDegreeLog (Nat.card ka) s ∣ j}.Finite ∧
        (A₂.map (· ^ j)).sum - (A₁.map (· ^ j)).sum =
          algebraMap E (AlgebraicClosure E)
            (∑ᶠ (s : ValuationSubring K) (_ : s ≠ ⊤ ∧ s ∉ S ∧ placeDegreeLog (Nat.card ka) s ∣ j),
              (placeDegreeLog (Nat.card ka) s : E) * trF R s (j / placeDegreeLog (Nat.card ka) s))) ∧
      ∀ β ∈ A₂, ∃ γ : AlgebraicClosure E, β = (Nat.card ka : AlgebraicClosure E) * γ ∧
        ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → HE.below w ∉ S → ∀ g, HE.FrobAt g w →
          Polynomial.eval (γ ^ placeDegreeLog (Nat.card ka) (HE.below w))
            ((Matrix.charpoly (R g⁻¹ : Matrix (Fin n) (Fin n) E)).map (algebraMap E (AlgebraicClosure E))) = 0

end EigenvalueRatioUnit
end G
end PadicSections
