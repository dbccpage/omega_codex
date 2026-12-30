import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KummerTheory.WeilPairingKummerMap

noncomputable section

namespace PadicSections
namespace V

open B

def PiDSurj_Hyp (p : ℕ) (k FYk FY : Type) [Field k] [Field FYk] [Field FY] [Algebra k FYk]
    [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (e : ℕ → PicardZero (AlgebraicClosure k) FY → PicardZero (AlgebraicClosure k) FY → AlgebraicClosure k)
    (κ : TowGrp k FY (AlgebraicClosure FY) p → TateMod (AlgebraicClosure k) FY p) : Prop :=
  TowHyp k FYk FY (AlgebraicClosure FY) ∧ IsFunField (AlgebraicClosure k) FY ∧
    IsPerfectWeilPairingFamily p e ∧ IsKummerMapForPairings p e κ

def PicPrimePowTorsionFinite : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FY : Type) [Field FY]
    [Algebra (AlgebraicClosure k) FY], IsFunField (AlgebraicClosure k) FY →
    ∀ n : ℕ, Finite (Pic0Tors (AlgebraicClosure k) FY (p ^ n))

def TorsionClassKummerRepresentative : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY],
    TowHyp k FYk FY (AlgebraicClosure FY) →
    ∀ (n : ℕ) (x : PicardZero (AlgebraicClosure k) FY), (p ^ n) • x = 0 →
      ∃ (D : DegreeZeroDivisors (AlgebraicClosure k) FY) (h : FY) (w : TowerField₂ k FY (AlgebraicClosure FY) p),
        DegreeZeroClass D = x ∧ h ≠ 0 ∧
        IsDivOf (AlgebraicClosure k) FY h ((p ^ n) • (D : HDiv (AlgebraicClosure k) FY)) ∧
        w ^ (p ^ n) = algebraMap FY (TowerField₂ k FY (AlgebraicClosure FY) p) h

def KummerImagePairingNondegenerate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY] e κ,
    PiDSurj_Hyp p k FYk FY e κ →
    ∀ (n : ℕ) (x : PicardZero (AlgebraicClosure k) FY), (p ^ n) • x = 0 →
      (∀ σ, e n x ((κ σ).1 n) = 1) → x = 0

def KummerMapLevelAdditive : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY] e κ,
    PiDSurj_Hyp p k FYk FY e κ →
    ∀ (n : ℕ) (σ τ : TowGrp k FY (AlgebraicClosure FY) p),
      (κ (σ * τ)).1 n = (κ σ).1 n + (κ τ).1 n

def KummerMapLevelSurjective : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY] e κ,
    PiDSurj_Hyp p k FYk FY e κ → ∀ n : ℕ, Finite (Pic0Tors (AlgebraicClosure k) FY (p ^ n)) →
    ∀ t : PicardZero (AlgebraicClosure k) FY, (p ^ n) • t = 0 → ∃ σ, (κ σ).1 n = t

def KummerMapFibreClosed : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY] e κ,
    PiDSurj_Hyp p k FYk FY e κ → ∀ (n : ℕ) (t : PicardZero (AlgebraicClosure k) FY),
      IsClosed {σ : TowGrp k FY (AlgebraicClosure FY) p | (κ σ).1 n = t}

end V
end PadicSections

end
