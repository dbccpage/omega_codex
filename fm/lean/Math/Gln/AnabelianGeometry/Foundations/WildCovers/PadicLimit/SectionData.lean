import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.PadicLimit.SmallSection

namespace PadicSections
namespace Y

open B

def DiscSectionData {k : Type} [Field k] {FY : Type} [Field FY] [Algebra (AlgebraicClosure k) FY]
    {p : ℕ} [Fact p.Prime] {jp : AlgebraicClosure k →+* ℂ_[p]} {Fbp : Type} [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp) {g : ℕ}
    (Qs : Fin g → HPlace (AlgebraicClosure k) FY) (Qb : Fin g → HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp) (ta : Fin g → FY)
    (D₀ : DegreeZeroDivisors (AlgebraicClosure k) FY) (E : HDiv (AlgebraicClosure k) FY) (s : FY)
    (v : Fin g → FY) : Prop :=
  s ∈ Gp.discRing2 W ∧ s ≠ 0 ∧ (∀ b, v b ∈ Gp.discRing2 W) ∧ s ∈ LSp E ∧ (∀ b, v b ∈ LSp E) ∧
    (∀ a, ta a * s ∈ Gp.discRing2 (Qb a) ∧ V.IsFunctionValueAtPlace (Qs a) (ta a * s) 0) ∧
    (∃ κ : AlgebraicClosure k, κ ≠ 0 ∧ ∀ a b, ta a * v b ∈ Gp.discRing2 (Qb a) ∧
      V.IsFunctionValueAtPlace (Qs a) (ta a * v b) (if a = b then κ else 0)) ∧
    ∀ (R : Fin g → HPlace (AlgebraicClosure k) FY) (P : HPlace (AlgebraicClosure k) FY) (D : DegreeZeroDivisors (AlgebraicClosure k) FY),
      (D : HDiv (AlgebraicClosure k) FY) =
        (Finsupp.single (HPlace.push τ' P) 1 - Finsupp.single P 1) -
          (D₀ : HDiv (AlgebraicClosure k) FY) →
      (∀ a, Gp.RedAt (R a) (Qb a)) → Gp.RedAt P W →
      (∃ hD : (∑ a, Finsupp.single (R a) (1 : ℤ) - ∑ a, Finsupp.single (Qs a) 1) ∈
          DegreeZeroDivisors (AlgebraicClosure k) FY,
        (QuotientAddGroup.mk ⟨_, hD⟩ : PicardZero (AlgebraicClosure k) FY) = QuotientAddGroup.mk D) →
      ∀ f ∈ LSp E, (∀ a, V.IsFunctionValueAtPlace (R a) (ta a * f) 0) → V.IsFunctionValueAtPlace P f 0

def DiscSectionDataExists : Prop :=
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
      ∃ (E : HDiv (AlgebraicClosure k) FY) (s : FY) (v : Fin g → FY),
        DiscSectionData Gp τ' W Qs Qb ta D₀ E s v

def DiscSectionEstimate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ)
    (pts : ℕ → HPlace k FYk) (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY),
    PadicLimitHypotheses p k FYk FY act δ q m pts jp Fbp Gp τ' →
    ∀ y : ℕ → HPlace (AlgebraicClosure k) FY,
      (∀ i (a : FYk), algebraMap FYk FY a ∈ (y i).1 ↔ a ∈ (pts i).1) →
    ∀ (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp) (g : ℕ) (Qs : Fin g → HPlace (AlgebraicClosure k) FY)
      (Qb : Fin g → HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp) (ta : Fin g → FY),
      NonspecialLocalFrame Gp Qs Qb ta → (∀ a, Qb a ≠ W) →
      (∀ (a : Fin g) (P : HPlace (AlgebraicClosure k) FY), Gp.RedAt P W →
        ¬ Gp.RedAt (HPlace.push τ' P) (Qb a)) →
      (∀ i, Gp.RedAt (y (ψ i)) W) →
    ∀ (D₀ : DegreeZeroDivisors (AlgebraicClosure k) FY) (E : HDiv (AlgebraicClosure k) FY) (s : FY)
      (v : Fin g → FY), DiscSectionData Gp τ' W Qs Qb ta D₀ E s v →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop, ∀ D : DegreeZeroDivisors (AlgebraicClosure k) FY,
        (D : HDiv (AlgebraicClosure k) FY) =
          (Finsupp.single (HPlace.push τ' (y (ψ i))) 1 - Finsupp.single (y (ψ i)) 1) -
            (D₀ : HDiv (AlgebraicClosure k) FY) →
        IsDiscDivisorDifference Gp Qs Qb ta (QuotientAddGroup.mk D) ε) →
      PlaceValuesTendsto jp (fun i => y (ψ i)) s 0

def DiscFunctionIntegralValue : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ)
    (pts : ℕ → HPlace k FYk) (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY),
    PadicLimitHypotheses p k FYk FY act δ q m pts jp Fbp Gp τ' →
    ∀ (W' : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp) (h : FY), h ∈ Gp.discRing2 W' →
      ∀ P : HPlace (AlgebraicClosure k) FY, Gp.RedAt P W' →
        ∃ d : AlgebraicClosure k, V.IsFunctionValueAtPlace P h d ∧ ‖jp d‖ ≤ 1

def DiscFunctionLipschitz : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ)
    (pts : ℕ → HPlace k FYk) (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY),
    PadicLimitHypotheses p k FYk FY act δ q m pts jp Fbp Gp τ' →
    ∀ (W' : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp) (t h : FY), t ∈ Gp.discRing2 W' → IsUnif W' (Gp.red t) →
      h ∈ Gp.discRing2 W' → ∀ (P P' : HPlace (AlgebraicClosure k) FY) (c c' d d' : AlgebraicClosure k),
        Gp.RedAt P W' → Gp.RedAt P' W' → V.IsFunctionValueAtPlace P t c → V.IsFunctionValueAtPlace P' t c' →
        V.IsFunctionValueAtPlace P h d → V.IsFunctionValueAtPlace P' h d' → ‖jp d - jp d'‖ ≤ ‖jp c - jp c'‖

end Y
end PadicSections
