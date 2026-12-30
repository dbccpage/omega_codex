import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement02

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def VSplPt {N m : ℕ} (n : ℕ) (y₀ : HPlace k F) (W₁ : HDiv k F) (ph : Fin m → F)
    (S : Finset (HPlace k F)) : Prop :=
  W₁.deg = N ∧ LinearIndependent k ph ∧ (∀ r, ph r ∈ LSp ((n : ℤ) • W₁ + Finsupp.single y₀ 1)) ∧
  ∀ w : HPlace k F, w ∉ S → ∃ (Z : Fin N → HPlace k F) (a : Fin m → k),
    (∀ j, Z j ≠ w) ∧ (∀ i j, i ≠ j → Z i ≠ Z j) ∧
    IsDivOf k F (∑ r, a r • ph r)
      ((n : ℤ) • ∑ j, Finsupp.single (Z j) (1 : ℤ) + Finsupp.single w 1 - (n : ℤ) • W₁ -
        Finsupp.single y₀ 1)

section Gen
variable {K₁ : Type} [Field K₁] [Algebra k K₁]

def GeneralizedPointSubring (z : (F →ₐ[k] K₁) ⊕ HPlace k F) (P : HPlace k K₁) : ValuationSubring F :=
  Sum.elim (fun u => VBs u P) (fun Q => Q.1) z

def GeneralizedPointDivisor (z : (F →ₐ[k] K₁) ⊕ HPlace k F) (P : HPlace k K₁) : HDiv k F :=
  Sum.elim (fun u => VPt u P) (fun Q => Finsupp.single Q 1) z

def VSplGen {N m : ℕ} (n : ℕ) (y₀ : HPlace k F) (y : F →ₐ[k] K₁)
    (z : Fin N → (F →ₐ[k] K₁) ⊕ HPlace k F)
    (W₁ : HDiv k F) (ph : Fin m → F) (c : Fin m → K₁) (bad : Finset (HPlace k K₁)) : Prop :=
  W₁.deg = N ∧ LinearIndependent k ph ∧ (∀ r, ph r ∈ LSp ((n : ℤ) • W₁ + Finsupp.single y₀ 1)) ∧
  ∀ P : HPlace k K₁, P ∉ bad →
    (∀ j, GeneralizedPointSubring (z j) P ≠ VBs y P) ∧ (∀ i j, i ≠ j → GeneralizedPointSubring (z i) P ≠ GeneralizedPointSubring (z j) P) ∧
    (∀ j, GeneralizedPointSubring (z j) P ≠ ⊤) ∧ VBs y P ≠ ⊤ ∧
    ∃ a : Fin m → k, (∀ r, VValAt P (c r) (a r)) ∧
      IsDivOf k F (∑ r, a r • ph r)
        ((n : ℤ) • ∑ j, GeneralizedPointDivisor (z j) P + VPt y P - (n : ℤ) • W₁ - Finsupp.single y₀ 1)

end Gen

def PointwiseMovingPointData : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), MovingPointHypotheses k F p l n →
    ∀ y₀ : HPlace k F, ∃ (N m : ℕ) (W₁ : HDiv k F) (ph : Fin m → F) (S : Finset (HPlace k F)),
      VSplPt (N := N) n y₀ W₁ ph S

def GenericMovingPointDataOfPointwise : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), MovingPointHypotheses k F p l n →
    ∀ (y₀ : HPlace k F) (N m : ℕ) (W₁ : HDiv k F) (ph : Fin m → F) (S : Finset (HPlace k F)),
      VSplPt (N := N) n y₀ W₁ ph S →
      ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra k K₁), IsFunField k K₁ ∧
        ∃ (y : F →ₐ[k] K₁) (z : Fin N → (F →ₐ[k] K₁) ⊕ HPlace k F) (c : Fin m → K₁)
          (bad : Finset (HPlace k K₁)), VSplGen n y₀ y z W₁ ph c bad

def ConstantPointAbsorption : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), MovingPointHypotheses k F p l n →
    ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ (N m : ℕ) (y₀ : HPlace k F) (y : F →ₐ[k] K₁) (z : Fin N → (F →ₐ[k] K₁) ⊕ HPlace k F)
      (W₁ : HDiv k F) (ph : Fin m → F) (c : Fin m → K₁) (bad : Finset (HPlace k K₁)),
      VSplGen n y₀ y z W₁ ph c bad →
      ∃ (N' m' : ℕ) (z' : Fin N' → F →ₐ[k] K₁) (W₁' : HDiv k F) (ph' : Fin m' → F)
        (c' : Fin m' → K₁) (bad' : Finset (HPlace k K₁)), IsOneMovingPointFamily n y₀ y z' W₁' ph' c' bad'

theorem vOne_of_spl (h1 : PointwiseMovingPointData) (h2 : GenericMovingPointDataOfPointwise) (h3 : ConstantPointAbsorption) : OneMovingPointExists := by
  intro k F _ _ _ p l n hs y₀
  obtain ⟨N, m, W₁, ph, S, hP⟩ := h1 k F p l n hs y₀
  obtain ⟨K₁, _, _, hK, y, z, c, bad, hG⟩ := h2 k F p l n hs y₀ N m W₁ ph S hP
  obtain ⟨N', m', z', W₁', ph', c', bad', hO⟩ := h3 k F p l n hs K₁ hK N m y₀ y z W₁ ph c bad hG
  exact ⟨K₁, inferInstance, inferInstance, hK, N', m', y, z', W₁', ph', c', bad', hO⟩

end G
end PadicSections

end
