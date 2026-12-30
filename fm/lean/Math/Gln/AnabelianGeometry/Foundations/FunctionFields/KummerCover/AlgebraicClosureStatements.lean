import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.LocalDivisorClasses.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.PicardTorsion
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements

noncomputable section

open Polynomial

namespace PadicSections
namespace H

open PadicSections.B

def AlgClosedAlgebraicEquivClosure : Prop :=
  ∀ (L E : Type) [Field L] [Field E] [IsAlgClosed E] [Algebra L E], Algebra.IsAlgebraic L E →
    Nonempty (AlgebraicClosure L ≃ₐ[L] E)

def OrderDivisibleEverywhere {K F : Type} [Field K] [Field F] [Algebra K F] (n : ℕ) (f : F) : Prop :=
  ∀ V : HPlace K F, ∃ h : F, V.1.valuation (f / h ^ n) = 1

def ChevalleyWeilKummer : Prop :=
  ∀ (L FL : Type) [Field L] [NumberField L] [Field FL] [Algebra L FL], IsFunField L FL →
    ∀ (n : ℕ), 0 < n → ∀ f : FL, f ≠ 0 → OrderDivisibleEverywhere (K := L) n f →
    ∃ T : Finset L, ∀ (x : HPlace L FL) (c : L), x.deg = 1 → V.IsFunctionValueAtPlace x f c → c ≠ 0 →
      ∃ t ∈ T, ∃ b : L, c = t * b ^ n

def HurwitzUnramifiedKummerGenus : Prop :=
  ∀ (k F F' : Type) [Field k] [CharZero k] [Field F] [Field F'] [Algebra k F] [Algebra F F']
    [Algebra k F'] [IsScalarTower k F F'], IsFunField k F → IsFunField k F' →
    ∀ (g : ℤ) (n : ℕ) (f : F) (y : F'), IsGenus k F g → 0 < n →
      y ^ n = algebraMap F F' f → IntermediateField.adjoin F {y} = ⊤ →
      Module.finrank F F' = n → OrderDivisibleEverywhere (K := k) n f →
      IsGenus k F' ((n : ℤ) * (g - 1) + 1)

def KummerSplitAtPoint : Prop :=
  ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra F F'] [Algebra k F']
    [IsScalarTower k F F'] (n : ℕ) (f : F) (y : F') (x : HPlace k F) (b : k),
    0 < n → (n : k) ≠ 0 → y ^ n = algebraMap F F' f → IntermediateField.adjoin F {y} = ⊤ →
    Module.finrank F F' = n → x.deg = 1 → b ≠ 0 → V.IsFunctionValueAtPlace x f (b ^ n) →
    ∃ Q : HPlace k F', Q.deg = 1 ∧ (∀ a : F, algebraMap F F' a ∈ Q.1 ↔ a ∈ x.1) ∧
      V.IsFunctionValueAtPlace Q y b

def ConstantExtensionGaloisAction : Prop :=
  ∀ (k FYk : Type) [Field k] [NumberField k] [Field FYk] [Algebra k FYk], IsFunField k FYk →
    ∃ (FY : Type) (_ : Field FY) (_ : Algebra (AlgebraicClosure k) FY) (_ : Algebra FYk FY)
      (act : (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) → ConstantPreservingAut₃ (AlgebraicClosure k) FY),
      IsFunField (AlgebraicClosure k) FY ∧ V.IsConstantFieldExtension k FYk (AlgebraicClosure k) FY ∧
      (∀ z : k, algebraMap FYk FY (algebraMap k FYk z) =
        algebraMap (AlgebraicClosure k) FY (algebraMap k (AlgebraicClosure k) z)) ∧
      (∀ γ (z : AlgebraicClosure k), (act γ).σ (algebraMap (AlgebraicClosure k) FY z) =
        algebraMap (AlgebraicClosure k) FY (γ z)) ∧
      (∀ γ (f : FYk), (act γ).σ (algebraMap FYk FY f) = algebraMap FYk FY f) ∧
      (∀ γ γ' (f : FY), (act (γ * γ')).σ f = (act γ).σ ((act γ').σ f)) ∧
      ∀ σ : FYk ≃ₐ[k] FYk, ∃ τ : ConstantPreservingAut₃ (AlgebraicClosure k) FY,
        (∀ z : AlgebraicClosure k, τ.σ (algebraMap (AlgebraicClosure k) FY z) =
          algebraMap (AlgebraicClosure k) FY z) ∧
        (∀ f : FYk, τ.σ (algebraMap FYk FY f) = algebraMap FYk FY (σ f)) ∧
        ∀ γ (f : FY), (act γ).σ (τ.σ f) = τ.σ ((act γ).σ f)

def KummerCoverGoodReduction : Prop :=
  ∀ (E : Type) [Field E] [IsAlgClosed E] (O : ValuationSubring E) (F : Type) [Field F]
    [Algebra E F] (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : V.GoodRed E O F Fb) (F' : Type) [Field F'] [Algebra E F'] [Algebra F F']
    [IsScalarTower E F F'] (n : ℕ) (f : F) (y : F'),
    O ≠ ⊤ → G.NoDefect → 0 < n → ((n : IsLocalRing.ResidueField O) ≠ 0) →
    f ∈ G.A → G.A.valuation f = 1 → OrderDivisibleEverywhere (K := E) n f →
    OrderDivisibleEverywhere (K := IsLocalRing.ResidueField O) n (G.red f) →
    (∀ q : ℕ, q.Prime → q ∣ n → ∀ b : Fb, b ^ q ≠ G.red f) →
    y ^ n = algebraMap F F' f → IntermediateField.adjoin F {y} = ⊤ → Module.finrank F F' = n →
    ∃ (Fb' : Type) (_ : Field Fb') (_ : Algebra (IsLocalRing.ResidueField O) Fb')
      (G' : V.GoodRed E O F' Fb'), G'.NoDefect ∧ G'.genus = (n : ℤ) * (G.genus - 1) + 1 ∧
      ∀ a : F, algebraMap F F' a ∈ G'.A ↔ a ∈ G.A

end H
end PadicSections
