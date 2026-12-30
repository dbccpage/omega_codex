import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.PadicLimit.StagesPrimeToP
import Gln.AnabelianGeometry.Foundations.WildCovers.PadicLimit.DiscParameters

namespace PadicSections
namespace Y

open B

def TorsionShiftPrimeToP : Prop :=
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
      (∀ i, Gp.RedAt (y (ψ i)) W) → NonspecialLocalFrame Gp Qs Qb ta → (∀ a, Qb a ≠ W) →
      (∀ (a : Fin g) (P : HPlace (AlgebraicClosure k) FY), Gp.RedAt P W →
        ¬ Gp.RedAt (HPlace.push τ' P) (Qb a)) →
    ∀ N : ℕ, 1 ≤ N → Nat.Coprime N p →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop, ∀ D : DegreeZeroDivisors (AlgebraicClosure k) FY,
        (D : HDiv (AlgebraicClosure k) FY) =
          N • (Finsupp.single (HPlace.push τ' (y (ψ i))) 1 - Finsupp.single (y (ψ i)) 1) →
        IsDiscDivisorDifference Gp Qs Qb ta (QuotientAddGroup.mk D) ε) →
      ∃ D₀ : DegreeZeroDivisors (AlgebraicClosure k) FY, (∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop, ∀ D : DegreeZeroDivisors (AlgebraicClosure k) FY,
        (D : HDiv (AlgebraicClosure k) FY) =
          (Finsupp.single (HPlace.push τ' (y (ψ i))) 1 - Finsupp.single (y (ψ i)) 1) -
            (D₀ : HDiv (AlgebraicClosure k) FY) →
        IsDiscDivisorDifference Gp Qs Qb ta (QuotientAddGroup.mk D) ε)

def SmallDiscSectionExists : Prop :=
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
      (∀ i, Gp.RedAt (y (ψ i)) W) → NonspecialLocalFrame Gp Qs Qb ta → (∀ a, Qb a ≠ W) →
      (∀ (a : Fin g) (P : HPlace (AlgebraicClosure k) FY), Gp.RedAt P W →
        ¬ Gp.RedAt (HPlace.push τ' P) (Qb a)) →
    ∀ D₀ : DegreeZeroDivisors (AlgebraicClosure k) FY, (∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop, ∀ D : DegreeZeroDivisors (AlgebraicClosure k) FY,
        (D : HDiv (AlgebraicClosure k) FY) =
          (Finsupp.single (HPlace.push τ' (y (ψ i))) 1 - Finsupp.single (y (ψ i)) 1) -
            (D₀ : HDiv (AlgebraicClosure k) FY) →
        IsDiscDivisorDifference Gp Qs Qb ta (QuotientAddGroup.mk D) ε) →
      ∃ s : FY, s ∈ Gp.discRing2 W ∧ s ≠ 0 ∧ PlaceValuesTendsto jp (fun i => y (ψ i)) s 0

def DiscSeriesIntegralAlgebraic : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ)
    (pts : ℕ → HPlace k FYk) (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY),
    PadicLimitHypotheses p k FYk FY act δ q m pts jp Fbp Gp τ' →
    ∀ (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp) (u f : FY),
      u ∈ Gp.discRing2 W → IsUnif W (Gp.red u) → f ∈ Gp.discRing2 W → f ≠ 0 →
      ∃ S : PowerSeries (PadicComplexInt p),
        (∃ (cp : Polynomial (PadicComplexInt p)) (b : PowerSeries (PadicComplexInt p)), cp ≠ 0 ∧
          (∀ n, ∃ z : AlgebraicClosure k, jp z = ((cp.coeff n : PadicComplexInt p) : ℂ_[p])) ∧
          (cp : PowerSeries (PadicComplexInt p)) = S * b) ∧
        ∀ (P : HPlace (AlgebraicClosure k) FY) (c d : AlgebraicClosure k), Gp.RedAt P W → V.IsFunctionValueAtPlace P u c →
          V.IsFunctionValueAtPlace P f d → IsIntegralSeriesSum S (jp c) (jp d)

end Y
end PadicSections
