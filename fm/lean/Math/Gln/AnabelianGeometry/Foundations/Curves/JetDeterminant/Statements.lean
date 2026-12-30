import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def ResidueMatrixKernelVector : Prop :=
  ∀ (k K₁ : Type) [Field k] [IsAlgClosed k] [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ (P : HPlace k K₁) (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K₁),
      (∀ i j, P.1.valuation (M i j) ≤ 1) → P.1.valuation M.det < 1 →
      ∃ b : ι → k, b ≠ 0 ∧ ∀ j, P.1.valuation (∑ i, algebraMap k K₁ (b i) * M i j) < 1

def EffectiveDivisorsOnFinsetOfDegreeFinite : Prop :=
  ∀ (k K₁ : Type) [Field k] [IsAlgClosed k] [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ (S : Finset (HPlace k K₁)) (d : ℤ),
      {X : HDiv k K₁ | 0 ≤ X ∧ (∀ P, P ∉ S → X P = 0) ∧ X.deg = d}.Finite

end G
end PadicSections

end
