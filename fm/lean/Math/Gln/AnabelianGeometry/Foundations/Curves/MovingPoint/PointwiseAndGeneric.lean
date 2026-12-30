import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Splitting
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement02

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

section Gen
variable {K₁ : Type} [Field K₁] [Algebra k K₁]

end Gen

def MovingPointPointwise : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ y₀ : HPlace k F, ∃ (N m : ℕ) (W₁ : HDiv k F) (ph : Fin m → F) (S : Finset (HPlace k F)),
      VSplPt (N := N) n y₀ W₁ ph S

def MovingPointGeneric : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ (y₀ : HPlace k F) (N m : ℕ) (W₁ : HDiv k F) (ph : Fin m → F) (S : Finset (HPlace k F)),
      VSplPt (N := N) n y₀ W₁ ph S →
      ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra k K₁), IsFunField k K₁ ∧
        ∃ (y : F →ₐ[k] K₁) (z : Fin N → (F →ₐ[k] K₁) ⊕ HPlace k F) (c : Fin m → K₁)
          (bad : Finset (HPlace k K₁)), VSplGen n y₀ y z W₁ ph c bad

def MovingPointAbsorption : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ (N m : ℕ) (y₀ : HPlace k F) (y : F →ₐ[k] K₁) (z : Fin N → (F →ₐ[k] K₁) ⊕ HPlace k F)
      (W₁ : HDiv k F) (ph : Fin m → F) (c : Fin m → K₁) (bad : Finset (HPlace k K₁)),
      VSplGen n y₀ y z W₁ ph c bad →
      ∃ (N' m' : ℕ) (z' : Fin N' → F →ₐ[k] K₁) (W₁' : HDiv k F) (ph' : Fin m' → F)
        (c' : Fin m' → K₁) (bad' : Finset (HPlace k K₁)), IsOneMovingPointFamily n y₀ y z' W₁' ph' c' bad'

theorem sa_vOne_of_spl (h1 : MovingPointPointwise) (h2 : MovingPointGeneric) (h3 : MovingPointAbsorption) : MovingPointExists := by
  intro k F _ _ _ p l n hs y₀
  obtain ⟨N, m, W₁, ph, S, hP⟩ := h1 k F p l n hs y₀
  obtain ⟨K₁, _, _, hK, y, z, c, bad, hG⟩ := h2 k F p l n hs y₀ N m W₁ ph S hP
  obtain ⟨N', m', z', W₁', ph', c', bad', hO⟩ := h3 k F p l n hs K₁ hK N m y₀ y z W₁ ph c bad hG
  exact ⟨K₁, inferInstance, inferInstance, hK, N', m', y, z', W₁', ph', c', bad', hO⟩

end G
end PadicSections

end
