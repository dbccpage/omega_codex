import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.PadicLimit.Stages

namespace PadicSections
namespace Y

open B

def IsIntegralSeriesSum {p : ℕ} [Fact p.Prime] (s : PowerSeries (PadicComplexInt p)) (z v : ℂ_[p]) :
    Prop :=
  Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n,
    ((PowerSeries.coeff i s : PadicComplexInt p) : ℂ_[p]) * z ^ i) Filter.atTop (nhds v)

def PlaceValuesTendsto {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {FY : Type} [Field FY]
    [Algebra (AlgebraicClosure k) FY] (jp : AlgebraicClosure k →+* ℂ_[p])
    (z : ℕ → HPlace (AlgebraicClosure k) FY) (u : FY) (T : ℂ_[p]) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop,
    ∃ c : AlgebraicClosure k, V.IsFunctionValueAtPlace (z i) u c ∧ ‖jp c - T‖ < ε

def FrameParameterDeterminants : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ)
    (pts : ℕ → HPlace k FYk) (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY),
    PadicLimitHypotheses p k FYk FY act δ q m pts jp Fbp Gp τ' →
    ∀ (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp) (N g : ℕ)
      (Qs : Fin g → HPlace (AlgebraicClosure k) FY)
      (Qb : Fin g → HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp) (ta : Fin g → FY),
      1 ≤ N → NonspecialLocalFrame Gp Qs Qb ta → (∀ a, Qb a ≠ W) →
      (∀ (a : Fin g) (P : HPlace (AlgebraicClosure k) FY), Gp.RedAt P W →
        ¬ Gp.RedAt (HPlace.push τ' P) (Qb a)) →
      (∃ P₁ : HPlace (AlgebraicClosure k) FY, Gp.RedAt P₁ W ∧
        ∀ D : DegreeZeroDivisors (AlgebraicClosure k) FY, (D : HDiv (AlgebraicClosure k) FY) =
          N • (Finsupp.single (HPlace.push τ' P₁) 1 - Finsupp.single P₁ 1) →
        IsDiscDivisorDifference Gp Qs Qb ta (QuotientAddGroup.mk D) 1) →
      ∃ (u₀ : FY) (de : Fin g → PowerSeries (PadicComplexInt p)),
        u₀ ∈ Gp.discRing2 W ∧ IsUnif W (Gp.red u₀) ∧
        (∀ a, de a ≠ 0 → ∃ (cp : Polynomial (PadicComplexInt p))
            (b : PowerSeries (PadicComplexInt p)), cp ≠ 0 ∧
            (∀ n, ∃ z : AlgebraicClosure k, jp z = ((cp.coeff n : PadicComplexInt p) : ℂ_[p])) ∧
            (cp : PowerSeries (PadicComplexInt p)) = de a * b) ∧
        (∀ (P : HPlace (AlgebraicClosure k) FY) (c : AlgebraicClosure k) (ε : ℝ) (v : ℂ_[p]),
          Gp.RedAt P W → V.IsFunctionValueAtPlace P u₀ c →
          (∀ D : DegreeZeroDivisors (AlgebraicClosure k) FY, (D : HDiv (AlgebraicClosure k) FY) =
            N • (Finsupp.single (HPlace.push τ' P) 1 - Finsupp.single P 1) →
            IsDiscDivisorDifference Gp Qs Qb ta (QuotientAddGroup.mk D) ε) →
          ∀ a, IsIntegralSeriesSum (de a) (jp c) v → ‖v‖ ≤ ε) ∧
        (∀ P : HPlace (AlgebraicClosure k) FY, Gp.RedAt P W →
          ∃ c : AlgebraicClosure k, V.IsFunctionValueAtPlace P u₀ c ∧ ‖jp c‖ < 1) ∧
        (∀ (P : HPlace (AlgebraicClosure k) FY) (c : AlgebraicClosure k), Gp.RedAt P W →
          V.IsFunctionValueAtPlace P u₀ c → (∀ a, IsIntegralSeriesSum (de a) (jp c) 0) →
          N • (Finsupp.single (HPlace.push τ' P) (1 : ℤ) - Finsupp.single P 1) ∈
            Prin (AlgebraicClosure k) FY)

def DiscParameterChangeTendsto : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ)
    (pts : ℕ → HPlace k FYk) (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY),
    PadicLimitHypotheses p k FYk FY act δ q m pts jp Fbp Gp τ' →
    ∀ (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp) (u u₀ : FY)
      (z : ℕ → HPlace (AlgebraicClosure k) FY) (T : ℂ_[p]),
      u ∈ Gp.discRing2 W → IsUnif W (Gp.red u) → u₀ ∈ Gp.discRing2 W → IsUnif W (Gp.red u₀) →
      (∀ i, Gp.RedAt (z i) W) → ‖T‖ < 1 → PlaceValuesTendsto jp z u T →
      ∃ T₀ : ℂ_[p], ‖T₀‖ < 1 ∧ PlaceValuesTendsto jp z u₀ T₀ ∧
        ((∃ c₀ : AlgebraicClosure k, jp c₀ = T₀) → ∃ c : AlgebraicClosure k, jp c = T)

def AlgebraicSeriesZeroAlgebraic : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (jp : AlgebraicClosure k →+* ℂ_[p])
    (s b : PowerSeries (PadicComplexInt p)) (cp : Polynomial (PadicComplexInt p)) (T : ℂ_[p]),
    cp ≠ 0 → (∀ n, ∃ z : AlgebraicClosure k, jp z = ((cp.coeff n : PadicComplexInt p) : ℂ_[p])) →
    (cp : PowerSeries (PadicComplexInt p)) = s * b → ‖T‖ < 1 → IsIntegralSeriesSum s T 0 →
    ∃ z : AlgebraicClosure k, jp z = T

def IntegralSeriesLipschitzOnDisc : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : PowerSeries (PadicComplexInt p)) (z w : ℂ_[p]), ‖z‖ < 1 → ‖w‖ < 1 →
    ∃ v v' : ℂ_[p], IsIntegralSeriesSum s z v ∧ IsIntegralSeriesSum s w v' ∧ ‖v - v'‖ ≤ ‖z - w‖

def NotAllDiscDifferencesNTorsion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ)
    (pts : ℕ → HPlace k FYk) (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY),
    PadicLimitHypotheses p k FYk FY act δ q m pts jp Fbp Gp τ' →
    ∀ (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp) (N : ℕ), 1 ≤ N →
      ¬ ∀ P : HPlace (AlgebraicClosure k) FY, Gp.RedAt P W →
        N • (Finsupp.single (HPlace.push τ' P) (1 : ℤ) - Finsupp.single P 1) ∈
          Prin (AlgebraicClosure k) FY

end Y
end PadicSections
