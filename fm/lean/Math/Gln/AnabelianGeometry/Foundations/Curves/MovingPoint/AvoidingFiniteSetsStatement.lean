import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.SplittingOffFiniteSet
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.PointwiseAndGeneric
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Splitting

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def MovingPointPointwiseAvoiding : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ y₀ : HPlace k F, ∃ (N m : ℕ) (W₁ : HDiv k F) (ph : Fin m → F),
      VSplPtT (N := N) n y₀ W₁ ph

def MovingPointGenericAvoiding : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ (y₀ : HPlace k F) (N m : ℕ) (W₁ : HDiv k F) (ph : Fin m → F),
      VSplPtT (N := N) n y₀ W₁ ph →
      ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra k K₁), IsFunField k K₁ ∧
        ∃ (y : F →ₐ[k] K₁) (z : Fin N → (F →ₐ[k] K₁) ⊕ HPlace k F) (c : Fin m → K₁)
          (bad : Finset (HPlace k K₁)), VSplGen n y₀ y z W₁ ph c bad

theorem movingPointExists_of_pointwiseAvoiding (h1 : MovingPointPointwiseAvoiding) (h2 : MovingPointGenericAvoiding) (h3 : MovingPointAbsorption) : MovingPointExists := by
  intro k F _ _ _ p l n hs y₀
  obtain ⟨N, m, W₁, ph, hP⟩ := h1 k F p l n hs y₀
  obtain ⟨K₁, _, _, hK, y, z, c, bad, hG⟩ := h2 k F p l n hs y₀ N m W₁ ph hP
  obtain ⟨N', m', z', W₁', ph', c', bad', hO⟩ := h3 k F p l n hs K₁ hK N m y₀ y z W₁ ph c bad hG
  exact ⟨K₁, inferInstance, inferInstance, hK, N', m', y, z', W₁', ph', c', bad', hO⟩

end G
end PadicSections

end
