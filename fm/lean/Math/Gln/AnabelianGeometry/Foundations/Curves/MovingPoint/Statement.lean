import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.OddCharacteristic.ExactFormsDefs
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def SaVStd (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ) : Prop :=
  IsAlgClosed k ∧ PadicSections.G.PicHyp k F ∧ CharP k p ∧ p.Prime ∧ p ≠ 2 ∧ IsFunField k F ∧ l.Prime ∧ l ≠ p ∧
    (∃ a : ℕ, n = l ^ a) ∧ p < n

section One
variable {K₁ : Type} [Field K₁] [Algebra k K₁]

end One

def MovingPointExists : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ y₀ : HPlace k F, ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra k K₁), IsFunField k K₁ ∧
      ∃ (N m : ℕ) (y : F →ₐ[k] K₁) (z : Fin N → F →ₐ[k] K₁) (W₁ : HDiv k F) (ph : Fin m → F)
        (c : Fin m → K₁) (bad : Finset (HPlace k K₁)), IsOneMovingPointFamily n y₀ y z W₁ ph c bad

def MovingPointPullbackRelation : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ (N m : ℕ) (y₀ : HPlace k F) (y : F →ₐ[k] K₁) (z : Fin N → F →ₐ[k] K₁) (W₁ : HDiv k F)
      (ph : Fin m → F) (c : Fin m → K₁) (bad : Finset (HPlace k K₁)),
      IsOneMovingPointFamily n y₀ y z W₁ ph c bad → PullbackRelationPrincipal n y z

def MovingPointFiniteness : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ (N m : ℕ) (y₀ : HPlace k F) (y : F →ₐ[k] K₁) (z : Fin N → F →ₐ[k] K₁) (W₁ : HDiv k F)
      (ph : Fin m → F) (c : Fin m → K₁) (bad : Finset (HPlace k K₁)),
      IsOneMovingPointFamily n y₀ y z W₁ ph c bad → PullbackRelationPrincipal n y z → PullbackClassesFinite p z W₁

def SaVBlockOut : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ y₀ : HPlace k F, ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra k K₁), IsFunField k K₁ ∧
      ∃ (N m : ℕ) (y : F →ₐ[k] K₁) (z : Fin N → F →ₐ[k] K₁) (W₁ : HDiv k F) (ph : Fin m → F)
        (c : Fin m → K₁) (bad : Finset (HPlace k K₁)),
        IsOneMovingPointFamily n y₀ y z W₁ ph c bad ∧ PullbackRelationPrincipal n y z ∧ PullbackClassesFinite p z W₁

theorem sa_vBlock_of (h1 : MovingPointExists) (h2 : MovingPointPullbackRelation) (h3 : MovingPointFiniteness) : SaVBlockOut := by
  intro k F _ _ _ p l n hs y₀
  obtain ⟨K₁, _, _, hK, N, m, y, z, W₁, ph, c, bad, hV⟩ := h1 k F p l n hs y₀
  have hr := h2 k F p l n hs K₁ hK N m y₀ y z W₁ ph c bad hV
  exact ⟨K₁, inferInstance, inferInstance, hK, N, m, y, z, W₁, ph, c, bad, hV, hr,
    h3 k F p l n hs K₁ hK N m y₀ y z W₁ ph c bad hV hr⟩

end G
end PadicSections

end
