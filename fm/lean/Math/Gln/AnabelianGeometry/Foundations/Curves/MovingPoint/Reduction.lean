import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.IntermediateStatements
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement02

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def DivisorPullbackExists : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ (z : F →ₐ[k] K₁) (D : HDiv k F), ∃ D' : HDiv k K₁, IsDivisorPullback z D D'

def DivisorPullbackUnique₂ : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ (z : F →ₐ[k] K₁) (D : HDiv k F) (D₁ D₂ : HDiv k K₁), IsDivisorPullback z D D₁ → IsDivisorPullback z D D₂ → D₁ = D₂

def DivisorPullbackPrincipal : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ (z : F →ₐ[k] K₁) (f : F) (D : HDiv k F) (D' : HDiv k K₁), f ≠ 0 → IsDivOf k F f D →
      IsDivisorPullback z D D' → IsDivOf k K₁ (z f) D'

def PullbackSumPrincipal : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ (N m : ℕ) (y₀ : HPlace k F) (y : F →ₐ[k] K₁) (z : Fin N → F →ₐ[k] K₁) (W₁ : HDiv k F)
      (ph : Fin m → F) (c : Fin m → K₁) (bad : Finset (HPlace k K₁)),
      IsOneMovingPointFamily n y₀ y z W₁ ph c bad →
      ∃ (μ : HDiv k K₁) (S : Finset (HPlace k F)), ∀ w : HPlace k F, w ∉ S →
        ∀ (Dz : Fin N → HDiv k K₁) (Dy : HDiv k K₁),
          (∀ j, IsDivisorPullback (z j) (Finsupp.single w 1) (Dz j)) → IsDivisorPullback y (Finsupp.single w 1) Dy →
          (n : ℤ) • ∑ j, Dz j + Dy + μ ∈ Prin k K₁

def DegreeZeroMovingLemma : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ (S : Finset (HPlace k F)) (de : HDiv k F), de.deg = 0 →
      ∃ (ws ws' : Multiset (HPlace k F)), (∀ w ∈ ws, w ∉ S) ∧ (∀ w ∈ ws', w ∉ S) ∧
        de - ((ws.map fun w => Finsupp.single w (1 : ℤ)).sum -
          (ws'.map fun w => Finsupp.single w (1 : ℤ)).sum) ∈ Prin k F

def JetDeterminantFiniteness : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ (N m : ℕ) (y₀ : HPlace k F) (y : F →ₐ[k] K₁) (z : Fin N → F →ₐ[k] K₁) (W₁ : HDiv k F)
      (ph : Fin m → F) (c : Fin m → K₁) (bad : Finset (HPlace k K₁)),
      IsOneMovingPointFamily n y₀ y z W₁ ph c bad → PullbackRelationPrincipal n y z →
      ∀ (c₀ : HDiv k F), c₀.deg = 0 → ∀ Ph' : Finset (HPlace k K₁),
        ∃ Q : Set (Pic k K₁), Q.Finite ∧ ∀ de : HDiv k F, de.deg = 0 →
          (∀ P : HPlace k K₁, P ∉ Ph' → ¬ WTh (k := k) p (c₀ + de + ∑ j, VPt (z j) P - W₁)) →
          ∀ Dz : Fin N → HDiv k K₁, (∀ j, IsDivisorPullback (z j) de (Dz j)) →
            (QuotientAddGroup.mk (((p - 1 : ℕ) : ℤ) • ∑ j, Dz j) : Pic k K₁) ∈ Q

def NormClassFiniteness : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ (y : F →ₐ[k] K₁) (Q : Set (Pic k K₁)), Q.Finite → ∀ q : ℤ, q ≠ 0 →
      {x : PicardZero k F | ∃ (de : HDiv k F) (h : de ∈ DegreeZeroDivisors k F),
        (QuotientAddGroup.mk (⟨de, h⟩ : DegreeZeroDivisors k F) : PicardZero k F) = x ∧
        ∃ Dy : HDiv k K₁, IsDivisorPullback y de Dy ∧ (QuotientAddGroup.mk (q • Dy) : Pic k K₁) ∈ Q}.Finite

def PlaceBelowMapExists : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ z : F →ₐ[k] K₁, ∃ zP : HPlace k K₁ → HPlace k F,
      (∀ P, (zP P).1 = VBs z P) ∧ (∀ P, VPt z P = Finsupp.single (zP P) 1) ∧
      Function.Surjective zP ∧ ∀ V : HPlace k F, (zP ⁻¹' {V}).Finite

def DivisorPullbackAdditive₂ : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ (z : F →ₐ[k] K₁) (D E : HDiv k F) (D' E' : HDiv k K₁), IsDivisorPullback z D D' → IsDivisorPullback z E E' →
      IsDivisorPullback z (D + E) (D' + E')

def NormOfPrincipalPullback : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ (z : F →ₐ[k] K₁) (D : HDiv k F) (D' : HDiv k K₁), IsDivisorPullback z D D' → D' ∈ Prin k K₁ →
      ((Module.finrank z.fieldRange K₁ : ℕ) : ℤ) • D ∈ Prin k F

def PullbackRelationOfLemmas : Prop :=
  PlaceBelowMapExists → DivisorPullbackExists → DivisorPullbackUnique₂ → DivisorPullbackAdditive₂ → DivisorPullbackPrincipal → PullbackSumPrincipal →
    DegreeZeroMovingLemma → MovingPointPullbackRelation

def MovingPointFinitenessOfLemmas : Prop :=
  PlaceBelowMapExists → DivisorPullbackExists → DivisorPullbackUnique₂ → DivisorPullbackAdditive₂ → DivisorPullbackPrincipal → NormOfPrincipalPullback →
    JetDeterminantFiniteness → NormClassFiniteness → MovingPointFiniteness

theorem sa_vRelFin_of (g2 : PullbackRelationOfLemmas) (g3 : MovingPointFinitenessOfLemmas) (hB : PlaceBelowMapExists)
    (hE : DivisorPullbackExists) (hU : DivisorPullbackUnique₂) (hA : DivisorPullbackAdditive₂) (hP : DivisorPullbackPrincipal)
    (hNP : NormOfPrincipalPullback) (hV : PullbackSumPrincipal) (hM : DegreeZeroMovingLemma) (hD : JetDeterminantFiniteness) (hN : NormClassFiniteness) :
    MovingPointPullbackRelation ∧ MovingPointFiniteness :=
  ⟨g2 hB hE hU hA hP hV hM, g3 hB hE hU hA hP hNP hD hN⟩

theorem sa_vBlock_of_leaves (h1 : MovingPointExists) (g2 : PullbackRelationOfLemmas) (g3 : MovingPointFinitenessOfLemmas)
    (hB : PlaceBelowMapExists) (hE : DivisorPullbackExists) (hU : DivisorPullbackUnique₂) (hA : DivisorPullbackAdditive₂)
    (hP : DivisorPullbackPrincipal) (hNP : NormOfPrincipalPullback) (hV : PullbackSumPrincipal) (hM : DegreeZeroMovingLemma) (hD : JetDeterminantFiniteness)
    (hN : NormClassFiniteness) : SaVBlockOut :=
  sa_vBlock_of h1 (g2 hB hE hU hA hP hV hM) (g3 hB hE hU hA hP hNP hD hN)

end G
end PadicSections

end
