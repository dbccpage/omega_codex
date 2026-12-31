import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Splitting

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def VSplPtT {N m : ℕ} (n : ℕ) (y₀ : HPlace k F) (W₁ : HDiv k F) (ph : Fin m → F) : Prop :=
  W₁.deg = N ∧ LinearIndependent k ph ∧ (∀ r, ph r ∈ LSp ((n : ℤ) • W₁ + Finsupp.single y₀ 1)) ∧
  ∀ T : Finset (HPlace k F), ∃ S : Finset (HPlace k F),
  ∀ w : HPlace k F, w ∉ S → ∃ (Z : Fin N → HPlace k F) (a : Fin m → k),
    (∀ j, Z j ∉ T) ∧ (∀ j, Z j ≠ w) ∧ (∀ i j, i ≠ j → Z i ≠ Z j) ∧
    IsDivOf k F (∑ r, a r • ph r)
      ((n : ℤ) • ∑ j, Finsupp.single (Z j) (1 : ℤ) + Finsupp.single w 1 - (n : ℤ) • W₁ -
        Finsupp.single y₀ 1)

def PointwiseDataAvoidingFinite : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), MovingPointHypotheses k F p l n →
    ∀ y₀ : HPlace k F, ∃ (N m : ℕ) (W₁ : HDiv k F) (ph : Fin m → F),
      VSplPtT (N := N) n y₀ W₁ ph

def GenericDataOfPointwiseAvoidingFinite : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), MovingPointHypotheses k F p l n →
    ∀ (y₀ : HPlace k F) (N m : ℕ) (W₁ : HDiv k F) (ph : Fin m → F),
      VSplPtT (N := N) n y₀ W₁ ph →
      ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra k K₁), IsFunField k K₁ ∧
        ∃ (y : F →ₐ[k] K₁) (z : Fin N → (F →ₐ[k] K₁) ⊕ HPlace k F) (c : Fin m → K₁)
          (bad : Finset (HPlace k K₁)), VSplGen n y₀ y z W₁ ph c bad

theorem oneMovingPointExists_of_avoidingFinite (h1 : PointwiseDataAvoidingFinite) (h2 : GenericDataOfPointwiseAvoidingFinite) (h3 : ConstantPointAbsorption) : OneMovingPointExists := by
  intro k F _ _ _ p l n hs y₀
  obtain ⟨N, m, W₁, ph, hP⟩ := h1 k F p l n hs y₀
  obtain ⟨K₁, _, _, hK, y, z, c, bad, hG⟩ := h2 k F p l n hs y₀ N m W₁ ph hP
  obtain ⟨N', m', z', W₁', ph', c', bad', hO⟩ := h3 k F p l n hs K₁ hK N m y₀ y z W₁ ph c bad hG
  exact ⟨K₁, inferInstance, inferInstance, hK, N', m', y, z', W₁', ph', c', bad', hO⟩

end G
end PadicSections

end
