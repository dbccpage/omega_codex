import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.PadicLimit.Assembly
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.LocalDivisorClasses.Statements


namespace PadicSections
namespace Y

open B

def PadicLimitConclusion (k : Type) [Field k] (FY : Type) [Field FY] [Algebra (AlgebraicClosure k) FY]
    {p : ℕ} [Fact p.Prime] (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (y : ℕ → HPlace (AlgebraicClosure k) FY) (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (φ : ℕ → ℕ) :
    Prop :=
  ∃ (Q : HPlace (AlgebraicClosure k) FY)
    (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp) (u : FY)
    (χ : ℕ → ℕ) (n : ℕ),
    u ∈ Gp.discRing2 W ∧ IsUnif W (Gp.red u) ∧ Gp.RedAt Q W ∧ V.IsFunctionValueAtPlace Q u 0 ∧
    StrictMono χ ∧ (∀ i, Gp.RedAt (y (φ (χ i))) W) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop,
      ∃ c : AlgebraicClosure k, V.IsFunctionValueAtPlace (y (φ (χ i))) u c ∧ ‖jp c‖ < ε) ∧
    1 ≤ n ∧ n • (Finsupp.single (HPlace.push τ' Q) (1 : ℤ) - Finsupp.single Q 1) ∈
      Prin (AlgebraicClosure k) FY

def PadicLimitOfPoints : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ)
    (pts : ℕ → HPlace k FYk) (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp),
    NumberFieldCoverData p k FYk FY act δ q m pts → Gp.NoDefect →
    (∃ U : Subgroup (AbsGaloisGroup k), IsOpen (U : Set (AbsGaloisGroup k)) ∧
      ∀ γ ∈ U, (∀ z : AlgebraicClosure k, ‖jp (γ z)‖ = ‖jp z‖) →
        ∀ f : FY, f ∈ Gp.A ↔ (act γ).σ f ∈ Gp.A) →
    (∀ f : FY, f ∈ Gp.A ↔ δ.σ f ∈ Gp.A) →
    IsNonHyperelliptic (AlgebraicClosure k) FY →
    ∀ y : ℕ → HPlace (AlgebraicClosure k) FY,
      (∀ i (a : FYk), algebraMap FYk FY a ∈ (y i).1 ↔ a ∈ (pts i).1) →
    ∀ τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY, τ'.σ = δ.σ ^ (q ^ (m - 1)) →
      (∀ Q : HPlace (AlgebraicClosure k) FY, HPlace.push τ' Q ≠ Q) →
      (∀ (Q : HPlace (AlgebraicClosure k) FY)
        (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp),
          Gp.RedAt Q W → ¬ Gp.RedAt (HPlace.push τ' Q) W) →
    ∀ φ : ℕ → ℕ, StrictMono φ → (∀ a : ℕ, ∃ i₀, ∀ i, i₀ ≤ i →
      ∃ b : PicardZero (AlgebraicClosure k) FY,
        (∀ γ : AbsGaloisGroup k, (∀ x ∈ Pic0Tors (AlgebraicClosure k) FY p,
            PicardZero.push placeDegreeAutInvariant_holds (act γ) x = x) →
          PicardZero.push placeDegreeAutInvariant_holds (act γ) b = b) ∧
        ∀ D : DegreeZeroDivisors (AlgebraicClosure k) FY, (D : HDiv (AlgebraicClosure k) FY) =
            Finsupp.single (HPlace.push τ' (y (φ i))) 1 - Finsupp.single (y (φ i)) 1 →
          p ^ a • b = q • (QuotientAddGroup.mk D : PicardZero (AlgebraicClosure k) FY)) →
      PadicLimitConclusion k FY jp Fbp Gp y τ' φ

def LimitLiesOverBasePoint : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (FY : Type) [Field FY]
    [Algebra (AlgebraicClosure k) FY] (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (FZ : Type) [Field FZ] [Algebra (AlgebraicClosure k) FZ] [Algebra FZ FY] (FZp : Type) [Field FZp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) FZp]
    (GZp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FZ FZp)
    (Wz : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) FZp)
    (zs : HPlace (AlgebraicClosure k) FZ) (xs : ℕ → HPlace (AlgebraicClosure k) FZ) (tp : FZ)
    (auxSequence : ℕ → AlgebraicClosure k) (padicAuxElement : ℂ_[p]) (y : ℕ → HPlace (AlgebraicClosure k) FY)
    (φ : ℕ → ℕ),
    (∀ c : AlgebraicClosure k,
      algebraMap FZ FY (algebraMap (AlgebraicClosure k) FZ c) = algebraMap (AlgebraicClosure k) FY c) →
    (∀ f : FZ, algebraMap FZ FY f ∈ Gp.A ↔ f ∈ GZp.A) →
    Gp.NoDefect → GZp.NoDefect →
    tp ∈ GZp.discRing2 Wz → IsUnif Wz (GZp.red tp) → (∀ i, GZp.RedAt (xs i) Wz) →
    (∀ W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp,
      (∃ (P : HPlace (AlgebraicClosure k) FY) (Vz : HPlace (AlgebraicClosure k) FZ), Gp.RedAt P W ∧
        Vz.1 = P.1.comap (algebraMap FZ FY) ∧ GZp.RedAt Vz Wz) →
      algebraMap FZ FY tp ∈ Gp.discRing2 W ∧
        ∀ P' : HPlace (AlgebraicClosure k) FY, Gp.RedAt P' W →
          ∃ Vz' : HPlace (AlgebraicClosure k) FZ, Vz'.1 = P'.1.comap (algebraMap FZ FY) ∧
            GZp.RedAt Vz' Wz) →
    (∀ i, (y (φ i)).1.comap (algebraMap FZ FY) = (xs (φ i)).1) →
    (∀ i, V.IsFunctionValueAtPlace (xs i) tp (auxSequence i)) →
    Filter.Tendsto (fun i => jp (auxSequence i)) Filter.atTop (nhds padicAuxElement) →
    (∀ c : AlgebraicClosure k, jp c = padicAuxElement → GZp.RedAt zs Wz ∧ V.IsFunctionValueAtPlace zs tp c) →
    ∀ (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY), PadicLimitConclusion k FY jp Fbp Gp y τ' φ →
      ∃ Q : HPlace (AlgebraicClosure k) FY, Q.1.comap (algebraMap FZ FY) = zs.1 ∧
        ∃ n : ℕ, 1 ≤ n ∧
          n • (Finsupp.single (HPlace.push τ' Q) (1 : ℤ) - Finsupp.single Q 1) ∈
            Prin (AlgebraicClosure k) FY

theorem padicLimitConclusion_of_limit_data (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type)
    [Field FYk] [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ)
    (pts : ℕ → HPlace k FYk) (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (FZ : Type) [Field FZ] [Algebra (AlgebraicClosure k) FZ] [Algebra FZ FY] (FZp : Type) [Field FZp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) FZp]
    (GZp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FZ FZp)
    (Wz : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) FZp)
    (zs : HPlace (AlgebraicClosure k) FZ) (xs : ℕ → HPlace (AlgebraicClosure k) FZ) (tp : FZ)
    (auxSequence : ℕ → AlgebraicClosure k) (padicAuxElement : ℂ_[p]) (hP : PadicLimitOfPoints) (hO : LimitLiesOverBasePoint)
    (h0 : NumberFieldCoverData p k FYk FY act δ q m pts) (hND : Gp.NoDefect)
    (hU : ∃ U : Subgroup (AbsGaloisGroup k), IsOpen (U : Set (AbsGaloisGroup k)) ∧
      ∀ γ ∈ U, (∀ z : AlgebraicClosure k, ‖jp (γ z)‖ = ‖jp z‖) →
        ∀ f : FY, f ∈ Gp.A ↔ (act γ).σ f ∈ Gp.A)
    (hδ : ∀ f : FY, f ∈ Gp.A ↔ δ.σ f ∈ Gp.A) (hNH : IsNonHyperelliptic (AlgebraicClosure k) FY)
    (hfree : ∀ τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY, τ'.σ = δ.σ ^ (q ^ (m - 1)) →
      ∀ Q : HPlace (AlgebraicClosure k) FY, HPlace.push τ' Q ≠ Q)
    (hdisc : ∀ τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY, τ'.σ = δ.σ ^ (q ^ (m - 1)) →
      ∀ (Q : HPlace (AlgebraicClosure k) FY)
        (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp),
          Gp.RedAt Q W → ¬ Gp.RedAt (HPlace.push τ' Q) W)
    (hc : ∀ c : AlgebraicClosure k,
      algebraMap FZ FY (algebraMap (AlgebraicClosure k) FZ c) = algebraMap (AlgebraicClosure k) FY c)
    (hA : ∀ f : FZ, algebraMap FZ FY f ∈ Gp.A ↔ f ∈ GZp.A)
    (hNDZ : GZp.NoDefect) (htp : tp ∈ GZp.discRing2 Wz) (htpu : IsUnif Wz (GZp.red tp))
    (hxs : ∀ i, GZp.RedAt (xs i) Wz)
    (hK5 : ∀ W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp,
      (∃ (P : HPlace (AlgebraicClosure k) FY) (Vz : HPlace (AlgebraicClosure k) FZ), Gp.RedAt P W ∧
        Vz.1 = P.1.comap (algebraMap FZ FY) ∧ GZp.RedAt Vz Wz) →
      algebraMap FZ FY tp ∈ Gp.discRing2 W ∧
        ∀ P' : HPlace (AlgebraicClosure k) FY, Gp.RedAt P' W →
          ∃ Vz' : HPlace (AlgebraicClosure k) FZ, Vz'.1 = P'.1.comap (algebraMap FZ FY) ∧
            GZp.RedAt Vz' Wz)
    (hover : ∀ (i : ℕ) (Y : HPlace (AlgebraicClosure k) FY),
      (∀ a : FYk, algebraMap FYk FY a ∈ Y.1 ↔ a ∈ (pts i).1) →
        Y.1.comap (algebraMap FZ FY) = (xs i).1)
    (htx : ∀ i, V.IsFunctionValueAtPlace (xs i) tp (auxSequence i))
    (htt : Filter.Tendsto (fun i => jp (auxSequence i)) Filter.atTop (nhds padicAuxElement))
    (hzt : ∀ c : AlgebraicClosure k, jp c = padicAuxElement → GZp.RedAt zs Wz ∧ V.IsFunctionValueAtPlace zs tp c) :
    PDivisibleSubsequenceConclusion p k FYk FY act δ q m pts FZ zs := by
  intro y hy τ' hτ' φ hφ hyp
  have hL := hP p k FYk FY act δ q m pts jp Fbp Gp h0 hND hU hδ hNH y hy τ' hτ' (hfree τ' hτ')
    (hdisc τ' hτ') φ hφ hyp
  exact hO p k FY jp Fbp Gp FZ FZp GZp Wz zs xs tp auxSequence padicAuxElement y φ hc hA hND hNDZ htp htpu hxs hK5
    (fun i => hover (φ i) (y (φ i)) (hy (φ i))) htx htt hzt τ' hL

end Y
end PadicSections
