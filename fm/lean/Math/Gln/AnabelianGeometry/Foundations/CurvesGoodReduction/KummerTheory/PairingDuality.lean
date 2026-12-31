import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KummerTheory.WeilPairingKummerMap

noncomputable section

namespace PadicSections
namespace V

open B

section Defs
variable {k FY : Type} [Field k] [Field FY] [Algebra (AlgebraicClosure k) FY]

def IsKummerRootDatum (p n : ℕ) (D : DegreeZeroDivisors (AlgebraicClosure k) FY) (h : FY)
    (w : TowerField₂ k FY (AlgebraicClosure FY) p) : Prop :=
  h ≠ 0 ∧ IsDivOf (AlgebraicClosure k) FY h ((p ^ n) • (D : HDiv (AlgebraicClosure k) FY)) ∧
    w ^ (p ^ n) = algebraMap FY (TowerField₂ k FY (AlgebraicClosure FY) p) h

end Defs

def PerfectSkewPairingDuality : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (A : Type) [AddCommGroup A] [Finite A]
    (N : ℕ) (e : A → A → K), 0 < N → (∀ x : A, N • x = 0) → (∀ x y, e x y ^ N = 1) →
    (∀ x x' y, e (x + x') y = e x y * e x' y) → (∀ x y, e y x = (e x y)⁻¹) →
    (∀ x, x ≠ 0 → ∃ y, e x y ≠ 1) →
    ∀ χ : A → K, (∀ x x', χ (x + x') = χ x * χ x') → (∀ x, χ x ^ N = 1) →
      (∃ t, ∀ x, e x t = χ x) ∧ ∀ t t', (∀ x, e x t = χ x) → (∀ x, e x t' = χ x) → t = t'

def KummerCocycleRootOfUnity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FY : Type) [Field FY]
    [Algebra (AlgebraicClosure k) FY] (n : ℕ) (σ : TowGrp k FY (AlgebraicClosure FY) p)
    (D : DegreeZeroDivisors (AlgebraicClosure k) FY) (h : FY) (w : TowerField₂ k FY (AlgebraicClosure FY) p),
    IsKummerRootDatum p n D h w → ∃ c : AlgebraicClosure k, c ^ (p ^ n) = 1 ∧
      σ w = ConstantInTowerField (L := k) (F := FY) (E := AlgebraicClosure FY) p c * w

def KummerCocycleClassInvariant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY],
    TowHyp k FYk FY (AlgebraicClosure FY) →
    ∀ (n : ℕ) (σ : TowGrp k FY (AlgebraicClosure FY) p) (D₁ D₂ : DegreeZeroDivisors (AlgebraicClosure k) FY)
      (h₁ h₂ : FY) (w₁ w₂ : TowerField₂ k FY (AlgebraicClosure FY) p) (c₁ c₂ : AlgebraicClosure k),
      IsKummerRootDatum p n D₁ h₁ w₁ → IsKummerRootDatum p n D₂ h₂ w₂ → DegreeZeroClass D₁ = DegreeZeroClass D₂ →
      σ w₁ = ConstantInTowerField (L := k) (F := FY) (E := AlgebraicClosure FY) p c₁ * w₁ →
      σ w₂ = ConstantInTowerField (L := k) (F := FY) (E := AlgebraicClosure FY) p c₂ * w₂ → c₁ = c₂

def KummerRootDatumExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY],
    TowHyp k FYk FY (AlgebraicClosure FY) →
    ∀ (n : ℕ) (x : PicardZero (AlgebraicClosure k) FY), (p ^ n) • x = 0 →
      ∃ (D : DegreeZeroDivisors (AlgebraicClosure k) FY) (h : FY) (w : TowerField₂ k FY (AlgebraicClosure FY) p),
        DegreeZeroClass D = x ∧ IsKummerRootDatum p n D h w

def KummerPicTorsionFinite : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY],
    TowHyp k FYk FY (AlgebraicClosure FY) → IsFunField (AlgebraicClosure k) FY →
    ∀ n : ℕ, Finite (Pic0Tors (AlgebraicClosure k) FY (p ^ n))

end V
end PadicSections

end
