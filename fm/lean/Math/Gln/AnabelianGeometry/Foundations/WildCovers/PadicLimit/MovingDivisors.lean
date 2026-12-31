import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.PadicLimit.SectionData

namespace PadicSections
namespace Y

open B

def PlaceReductionUnique₃ : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ)
    (pts : ℕ → HPlace k FYk) (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY),
    PadicLimitHypotheses p k FYk FY act δ q m pts jp Fbp Gp τ' →
    ∀ (P : HPlace (AlgebraicClosure k) FY) (W W' : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp),
      Gp.RedAt P W → Gp.RedAt P W' → W = W'

def DiscZeroUniformizer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ)
    (pts : ℕ → HPlace k FYk) (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY),
    PadicLimitHypotheses p k FYk FY act δ q m pts jp Fbp Gp τ' →
    ∀ (W' : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp) (t : FY), t ∈ Gp.discRing2 W' → IsUnif W' (Gp.red t) →
    ∀ Q : HPlace (AlgebraicClosure k) FY, Gp.RedAt Q W' → V.IsFunctionValueAtPlace Q t 0 →
      IsUnif Q t ∧ ∀ R : HPlace (AlgebraicClosure k) FY, Gp.RedAt R W' → R ≠ Q → ¬ V.IsFunctionValueAtPlace R t 0

def DivisorMovingOffReducedPlaces : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ)
    (pts : ℕ → HPlace k FYk) (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY),
    PadicLimitHypotheses p k FYk FY act δ q m pts jp Fbp Gp τ' →
    ∀ (D : HDiv (AlgebraicClosure k) FY) (WW : Finset (HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp)),
      ∃ D' : HDiv (AlgebraicClosure k) FY, D - D' ∈ Prin (AlgebraicClosure k) FY ∧
        ∀ P ∈ D'.support, ∀ W ∈ WW, ¬ Gp.RedAt P W

def ShiftDivisorNotPrincipal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ)
    (pts : ℕ → HPlace k FYk) (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY),
    PadicLimitHypotheses p k FYk FY act δ q m pts jp Fbp Gp τ' →
    ∀ (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp) (g : ℕ) (Qs : Fin g → HPlace (AlgebraicClosure k) FY)
      (Qb : Fin g → HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp) (ta : Fin g → FY),
      NonspecialLocalFrame Gp Qs Qb ta → (∀ a, Qb a ≠ W) →
      (∀ (a : Fin g) (P : HPlace (AlgebraicClosure k) FY), Gp.RedAt P W →
        ¬ Gp.RedAt (HPlace.push τ' P) (Qb a)) →
    ∀ D₀ : DegreeZeroDivisors (AlgebraicClosure k) FY,
      (∃ P₁ : HPlace (AlgebraicClosure k) FY, Gp.RedAt P₁ W ∧ ∀ D : DegreeZeroDivisors (AlgebraicClosure k) FY,
        (D : HDiv (AlgebraicClosure k) FY) =
          (Finsupp.single (HPlace.push τ' P₁) 1 - Finsupp.single P₁ 1) -
            (D₀ : HDiv (AlgebraicClosure k) FY) →
        IsDiscDivisorDifference Gp Qs Qb ta (QuotientAddGroup.mk D) 1) →
      (D₀ : HDiv (AlgebraicClosure k) FY) ∉ Prin (AlgebraicClosure k) FY

def ConstantScalesIntoMaximalIdeal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ)
    (pts : ℕ → HPlace k FYk) (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY),
    PadicLimitHypotheses p k FYk FY act δ q m pts jp Fbp Gp τ' →
    ∀ (n : ℕ) (f : Fin n → FY), ∃ c : AlgebraicClosure k, c ≠ 0 ∧
      ∀ j, Gp.A.valuation (algebraMap (AlgebraicClosure k) FY c * f j) < 1

def CanonicalRiemannRochNonHyperelliptic : Prop :=
  ∀ (K F : Type) [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F],
    IsFunField K F → ∀ g : ℕ, IsGenus K F g → IsNonHyperelliptic K F →
    ∃ Kc : HDiv K F,
      (∀ D₀ ∈ DegreeZeroDivisors K F, D₀ ∉ Prin K F → ∀ D₁ : HDiv K F, D₁ - (Kc - D₀) ∈ Prin K F →
        ∀ (Q : Fin g → HPlace K F) (t : Fin g → F), Function.Injective Q → (∀ a, D₁ (Q a) = 0) →
        (∀ a, IsUnif (Q a) (t a)) →
        (∃ s ∈ LSp D₁, s ≠ 0 ∧ ∀ Z : HPlace K F, D₁ Z = 0 → s ∈ Z.1) ∧
        ∃ v : Fin g → F, ∀ b, v b ∈ LSp (D₁ + ∑ a, Finsupp.single (Q a) 1) ∧
          (∀ Z : HPlace K F, D₁ Z = 0 → (∀ a, Z ≠ Q a) → v b ∈ Z.1) ∧
          ∀ a, V.IsFunctionValueAtPlace (Q a) (t a * v b) (if a = b then 1 else 0)) ∧
      ∀ (G : HDiv K F) (P P' : HPlace K F), P' ≠ P →
        G - (Kc - Finsupp.single P' 1 + Finsupp.single P 1) ∈ Prin K F → G P = 0 →
        ∀ f ∈ LSp G, V.IsFunctionValueAtPlace P f 0

end Y
end PadicSections
