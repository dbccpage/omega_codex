import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OddCharacteristic.ExactFormsDefs
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def MovingPointHypotheses (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ) : Prop :=
  IsAlgClosed k ∧ PadicSections.V.IsAlgebraicOverFiniteField k ∧ CharP k p ∧ p.Prime ∧ p ≠ 2 ∧ IsFunField k F ∧ l.Prime ∧ l ≠ p ∧
    (∃ a : ℕ, n = l ^ a) ∧ p < n

section One
variable {K₁ : Type} [Field K₁] [Algebra k K₁]

def IsOneMovingPointFamily {N m : ℕ} (n : ℕ) (y₀ : HPlace k F) (y : F →ₐ[k] K₁) (z : Fin N → F →ₐ[k] K₁)
    (W₁ : HDiv k F) (ph : Fin m → F) (c : Fin m → K₁) (bad : Finset (HPlace k K₁)) : Prop :=
  W₁.deg = N ∧ LinearIndependent k ph ∧ (∀ r, ph r ∈ LSp ((n : ℤ) • W₁ + Finsupp.single y₀ 1)) ∧
  ∀ P : HPlace k K₁, P ∉ bad →
    (∀ j, VBs (z j) P ≠ VBs y P) ∧ (∀ i j, i ≠ j → VBs (z i) P ≠ VBs (z j) P) ∧
    (∀ j, (VBs (z j) P ≠ ⊤)) ∧ VBs y P ≠ ⊤ ∧
    ∃ a : Fin m → k, (∀ r, VValAt P (c r) (a r)) ∧
      IsDivOf k F (∑ r, a r • ph r)
        ((n : ℤ) • ∑ j, VPt (z j) P + VPt y P - (n : ℤ) • W₁ - Finsupp.single y₀ 1)

def PullbackRelationPrincipal {N : ℕ} (n : ℕ) (y : F →ₐ[k] K₁) (z : Fin N → F →ₐ[k] K₁) : Prop :=
  ∀ (de : HDiv k F), de.deg = 0 → ∀ (Dz : Fin N → HDiv k K₁) (Dy : HDiv k K₁),
    (∀ j, IsDivisorPullback (z j) de (Dz j)) → IsDivisorPullback y de Dy → (n : ℤ) • ∑ j, Dz j + Dy ∈ Prin k K₁

def PullbackClassesFinite {N : ℕ} (p : ℕ) (z : Fin N → F →ₐ[k] K₁) (W₁ : HDiv k F) : Prop :=
  ∀ (c₀ : HDiv k F), c₀.deg = 0 → ∀ Ph' : Finset (HPlace k K₁),
    {x : PicardZero k F | ∃ (de : HDiv k F) (h : de ∈ DegreeZeroDivisors k F),
        (QuotientAddGroup.mk (⟨de, h⟩ : DegreeZeroDivisors k F) : PicardZero k F) = x ∧
        ∀ P : HPlace k K₁, P ∉ Ph' → ¬ WTh (k := k) p (c₀ + de + ∑ j, VPt (z j) P - W₁)}.Finite

end One

def OneMovingPointExists : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), MovingPointHypotheses k F p l n →
    ∀ y₀ : HPlace k F, ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra k K₁), IsFunField k K₁ ∧
      ∃ (N m : ℕ) (y : F →ₐ[k] K₁) (z : Fin N → F →ₐ[k] K₁) (W₁ : HDiv k F) (ph : Fin m → F)
        (c : Fin m → K₁) (bad : Finset (HPlace k K₁)), IsOneMovingPointFamily n y₀ y z W₁ ph c bad

def MovingPointPullbackRelation₂ : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), MovingPointHypotheses k F p l n →
    ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ (N m : ℕ) (y₀ : HPlace k F) (y : F →ₐ[k] K₁) (z : Fin N → F →ₐ[k] K₁) (W₁ : HDiv k F)
      (ph : Fin m → F) (c : Fin m → K₁) (bad : Finset (HPlace k K₁)),
      IsOneMovingPointFamily n y₀ y z W₁ ph c bad → PullbackRelationPrincipal n y z

def MovingPointClassFiniteness : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), MovingPointHypotheses k F p l n →
    ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ (N m : ℕ) (y₀ : HPlace k F) (y : F →ₐ[k] K₁) (z : Fin N → F →ₐ[k] K₁) (W₁ : HDiv k F)
      (ph : Fin m → F) (c : Fin m → K₁) (bad : Finset (HPlace k K₁)),
      IsOneMovingPointFamily n y₀ y z W₁ ph c bad → PullbackRelationPrincipal n y z → PullbackClassesFinite p z W₁

def VBlockOut : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), MovingPointHypotheses k F p l n →
    ∀ y₀ : HPlace k F, ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra k K₁), IsFunField k K₁ ∧
      ∃ (N m : ℕ) (y : F →ₐ[k] K₁) (z : Fin N → F →ₐ[k] K₁) (W₁ : HDiv k F) (ph : Fin m → F)
        (c : Fin m → K₁) (bad : Finset (HPlace k K₁)),
        IsOneMovingPointFamily n y₀ y z W₁ ph c bad ∧ PullbackRelationPrincipal n y z ∧ PullbackClassesFinite p z W₁

theorem vBlock_of (h1 : OneMovingPointExists) (h2 : MovingPointPullbackRelation₂) (h3 : MovingPointClassFiniteness) : VBlockOut := by
  intro k F _ _ _ p l n hs y₀
  obtain ⟨K₁, _, _, hK, N, m, y, z, W₁, ph, c, bad, hV⟩ := h1 k F p l n hs y₀
  have hr := h2 k F p l n hs K₁ hK N m y₀ y z W₁ ph c bad hV
  exact ⟨K₁, inferInstance, inferInstance, hK, N, m, y, z, W₁, ph, c, bad, hV, hr,
    h3 k F p l n hs K₁ hK N m y₀ y z W₁ ph c bad hV hr⟩

end G
end PadicSections

end
