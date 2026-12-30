import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KummerTheory.CoverGroupStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Statements

noncomputable section

namespace PadicSections
namespace V

open B

section Defs
variable {k FY : Type} [Field k] [Field FY] [Algebra (AlgebraicClosure k) FY]

def IsPerfectWeilPairingFamily (p : ℕ)
    (e : ℕ → PicardZero (AlgebraicClosure k) FY → PicardZero (AlgebraicClosure k) FY → AlgebraicClosure k) :
    Prop :=
  (∀ n, IsWeilPairingOfLevel (p ^ n) (e n) ∧ WeilPairingProperties₂ (p ^ n) (e n)) ∧
  (∀ n (x : PicardZero (AlgebraicClosure k) FY), (p ^ n) • x = 0 → x ≠ 0 →
    ∃ y : PicardZero (AlgebraicClosure k) FY, (p ^ n) • y = 0 ∧ e n x y ≠ 1) ∧
  ∀ n (x y : PicardZero (AlgebraicClosure k) FY), (p ^ n) • x = 0 → (p ^ (n + 1)) • y = 0 →
    e (n + 1) x y = e n x (p • y)

def IsKummerMapForPairings (p : ℕ)
    (e : ℕ → PicardZero (AlgebraicClosure k) FY → PicardZero (AlgebraicClosure k) FY → AlgebraicClosure k)
    (κ : TowGrp k FY (AlgebraicClosure FY) p → TateMod (AlgebraicClosure k) FY p) : Prop :=
  ∀ (n : ℕ) (σ : TowGrp k FY (AlgebraicClosure FY) p) (D : DegreeZeroDivisors (AlgebraicClosure k) FY) (h : FY)
    (w : TowerField₂ k FY (AlgebraicClosure FY) p), h ≠ 0 →
    IsDivOf (AlgebraicClosure k) FY h ((p ^ n) • (D : HDiv (AlgebraicClosure k) FY)) →
    w ^ (p ^ n) = algebraMap FY (TowerField₂ k FY (AlgebraicClosure FY) p) h →
    σ w = ConstantInTowerField (L := k) (F := FY) (E := AlgebraicClosure FY) p
      (e n (DegreeZeroClass D) ((κ σ).1 n)) * w

end Defs

def WeilPairingFamilyExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FY : Type) [Field FY]
    [Algebra (AlgebraicClosure k) FY], IsFunField (AlgebraicClosure k) FY →
    ∃ e : ℕ → PicardZero (AlgebraicClosure k) FY → PicardZero (AlgebraicClosure k) FY → AlgebraicClosure k,
      IsPerfectWeilPairingFamily p e

def KummerMapExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY],
    TowHyp k FYk FY (AlgebraicClosure FY) → IsFunField (AlgebraicClosure k) FY →
    ∀ e : ℕ → PicardZero (AlgebraicClosure k) FY → PicardZero (AlgebraicClosure k) FY → AlgebraicClosure k,
      IsPerfectWeilPairingFamily p e → ∃ κ, IsKummerMapForPairings p e κ

def KummerMapAdditive : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY],
    TowHyp k FYk FY (AlgebraicClosure FY) → IsFunField (AlgebraicClosure k) FY →
    ∀ e : ℕ → PicardZero (AlgebraicClosure k) FY → PicardZero (AlgebraicClosure k) FY → AlgebraicClosure k,
      IsPerfectWeilPairingFamily p e → ∀ κ, IsKummerMapForPairings p e κ →
        ∀ σ τ : TowGrp k FY (AlgebraicClosure FY) p, κ (σ * τ) = κ σ + κ τ

def KummerMapKernel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY],
    TowHyp k FYk FY (AlgebraicClosure FY) → IsFunField (AlgebraicClosure k) FY →
    ∀ (g : ℕ) (x : Fin g × Bool → TowGrp k FY (AlgebraicClosure FY) p),
      IsPresented p (TowGrp k FY (AlgebraicClosure FY) p) x {surfaceWord g} →
    ∀ ab : TowGrp k FY (AlgebraicClosure FY) p → S9T p g, Continuous ab →
      (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
    ∀ e : ℕ → PicardZero (AlgebraicClosure k) FY → PicardZero (AlgebraicClosure k) FY → AlgebraicClosure k,
      IsPerfectWeilPairingFamily p e → ∀ κ, IsKummerMapForPairings p e κ →
        ∀ σ : TowGrp k FY (AlgebraicClosure FY) p, κ σ = 0 ↔ ab σ = 0

def KummerMapSurjective : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY],
    TowHyp k FYk FY (AlgebraicClosure FY) → IsFunField (AlgebraicClosure k) FY →
    ∀ e : ℕ → PicardZero (AlgebraicClosure k) FY → PicardZero (AlgebraicClosure k) FY → AlgebraicClosure k,
      IsPerfectWeilPairingFamily p e → ∀ κ, IsKummerMapForPairings p e κ → Function.Surjective κ

def KummerMapEquivariant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : B.AbsGaloisGroup k → B.ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : B.ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (q m : ℕ) (pts : ℕ → B.HPlace k FYk), B.NumberFieldCoverWithPoints p k FYk FY act δ q m pts →
    ∀ (V₀ : B.HPlace k FYk) (W₀ : ValuationSubring (TowerField₂ k FY (AlgebraicClosure FY) p))
      (s₀ : B.AbsGaloisGroup k →* (TowerField₂ k FY (AlgebraicClosure FY) p ≃+* TowerField₂ k FY (AlgebraicClosure FY) p))
      (W : ℕ → ValuationSubring (TowerField₂ k FY (AlgebraicClosure FY) p))
      (s : ℕ → B.AbsGaloisGroup k →* (TowerField₂ k FY (AlgebraicClosure FY) p ≃+* TowerField₂ k FY (AlgebraicClosure FY) p))
      (α : B.AbsGaloisGroup k →* MulAut (TowGrp k FY (AlgebraicClosure FY) p))
      (c : ℕ → B.AbsGaloisGroup k → TowGrp k FY (AlgebraicClosure FY) p),
      TowSt_Pts k FYk FY (AlgebraicClosure FY) p V₀ W₀ s₀ pts W s α c →
    ∀ (δt : TowerField₂ k FY (AlgebraicClosure FY) p ≃+* TowerField₂ k FY (AlgebraicClosure FY) p)
      (δF : MulAut (TowGrp k FY (AlgebraicClosure FY) p)),
      (∀ f : FY, δt (algebraMap FY (TowerField₂ k FY (AlgebraicClosure FY) p) f) =
        algebraMap FY (TowerField₂ k FY (AlgebraicClosure FY) p) (δ.σ f)) →
      (∀ σ a, (δF σ) a = δt (σ (δt.symm a))) →
    ∀ e : ℕ → PicardZero (AlgebraicClosure k) FY → PicardZero (AlgebraicClosure k) FY → AlgebraicClosure k,
      IsPerfectWeilPairingFamily p e → ∀ κ, IsKummerMapForPairings p e κ →
        (∀ γ σ, κ (α γ σ) = TateMod.push p (act γ) (κ σ)) ∧
          ∀ σ, κ (δF σ) = TateMod.push p δ (κ σ)

def PointCocyclesKummer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : B.AbsGaloisGroup k → B.ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : B.ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (q m : ℕ) (pts : ℕ → B.HPlace k FYk), B.NumberFieldCoverWithPoints p k FYk FY act δ q m pts →
    ∀ (V₀ : B.HPlace k FYk) (W₀ : ValuationSubring (TowerField₂ k FY (AlgebraicClosure FY) p))
      (s₀ : B.AbsGaloisGroup k →* (TowerField₂ k FY (AlgebraicClosure FY) p ≃+* TowerField₂ k FY (AlgebraicClosure FY) p))
      (W : ℕ → ValuationSubring (TowerField₂ k FY (AlgebraicClosure FY) p))
      (s : ℕ → B.AbsGaloisGroup k →* (TowerField₂ k FY (AlgebraicClosure FY) p ≃+* TowerField₂ k FY (AlgebraicClosure FY) p))
      (α : B.AbsGaloisGroup k →* MulAut (TowGrp k FY (AlgebraicClosure FY) p))
      (c : ℕ → B.AbsGaloisGroup k → TowGrp k FY (AlgebraicClosure FY) p),
      TowSt_Pts k FYk FY (AlgebraicClosure FY) p V₀ W₀ s₀ pts W s α c →
    ∀ (δt : TowerField₂ k FY (AlgebraicClosure FY) p ≃+* TowerField₂ k FY (AlgebraicClosure FY) p)
      (δF : MulAut (TowGrp k FY (AlgebraicClosure FY) p)),
      (∀ f : FY, δt (algebraMap FY (TowerField₂ k FY (AlgebraicClosure FY) p) f) =
        algebraMap FY (TowerField₂ k FY (AlgebraicClosure FY) p) (δ.σ f)) →
      (∀ σ a, (δF σ) a = δt (σ (δt.symm a))) →
      (∀ z : TowGrp k FY (AlgebraicClosure FY) p, (∀ f, z * f = f * z) → z = 1) →
    ∀ e : ℕ → PicardZero (AlgebraicClosure k) FY → PicardZero (AlgebraicClosure k) FY → AlgebraicClosure k,
      IsPerfectWeilPairingFamily p e → ∀ κ, IsKummerMapForPairings p e κ → (∀ σ τ, κ (σ * τ) = κ σ + κ τ) →
    ∃ (ε ε' : ℤ) (P : ℕ → HPlace (AlgebraicClosure k) FY), ε ^ 2 = 1 ∧ ε' ^ 2 = 1 ∧
      (∀ i (a : FYk), algebraMap FYk FY a ∈ (P i).1 ↔ a ∈ (pts i).1) ∧
      (∀ (i i' : ℕ) (D : DegreeZeroDivisors (AlgebraicClosure k) FY),
        (D : HDiv (AlgebraicClosure k) FY) = Finsupp.single (P i) 1 - Finsupp.single (P i') 1 →
      ∃ b : ℕ → PicardZero (AlgebraicClosure k) FY,
        (∀ n, p ^ n • b n = (QuotientAddGroup.mk D : PicardZero (AlgebraicClosure k) FY)) ∧
        (∀ n, p • b (n + 1) = b n) ∧
        ∀ γ : AbsGaloisGroup k, ∃ x : TateMod (AlgebraicClosure k) FY p,
          (∀ n, x.1 n = PicardZero.push placeDegreeAutInvariant_holds (act γ) (b n) - b n) ∧
          x = ε • (κ (c i γ) - κ (c i' γ))) ∧
      ∀ τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY, τ'.σ = δ.σ ^ (q ^ (m - 1)) →
      ∀ (i : ℕ) (D : DegreeZeroDivisors (AlgebraicClosure k) FY),
        (D : HDiv (AlgebraicClosure k) FY) =
          Finsupp.single (HPlace.push τ' (P i)) 1 - Finsupp.single (P i) 1 →
      ∃ b : ℕ → PicardZero (AlgebraicClosure k) FY,
        (∀ n, p ^ n • b n = (QuotientAddGroup.mk D : PicardZero (AlgebraicClosure k) FY)) ∧
        (∀ n, p • b (n + 1) = b n) ∧
        ∀ (γ : AbsGaloisGroup k) (ξ : TowGrp k FY (AlgebraicClosure FY) p),
          (∀ f, α γ ((δF ^ q ^ (m - 1)) f) = ξ * (δF ^ q ^ (m - 1)) (α γ f) * ξ⁻¹) →
          ∃ x : TateMod (AlgebraicClosure k) FY p,
            (∀ n, x.1 n = PicardZero.push placeDegreeAutInvariant_holds (act γ) (b n) - b n) ∧
            x = ε' • (κ (c i γ) + κ ξ - κ ((δF ^ q ^ (m - 1)) (c i γ)))

end V
end PadicSections

end
