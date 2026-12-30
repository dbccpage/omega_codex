import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.DivisorClasses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Statements

universe u

namespace PadicSections
namespace V

open B

def PicTorsionFinite : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 → Finite (Pic0Tors k F N)

def IsConstantFieldExtension (k F K F' : Type u) [Field k] [Field F] [Field K] [Field F'] [Algebra k F]
    [Algebra k K] [Algebra K F'] [Algebra F F'] : Prop :=
  IntermediateField.adjoin K (Set.range (algebraMap F F')) = ⊤ ∧
    ∀ s : Finset F, LinearIndependent k (fun x : s => (x : F)) →
      LinearIndependent K (fun x : s => algebraMap F F' x)

def PicTorsionStableConstExt : Prop := ∀ (k F K F' : Type u) [Field k] [IsAlgClosed k] [Field F] [Field K]
  [IsAlgClosed K] [Field F'] [Algebra k F] [Algebra k K] [Algebra K F'] [Algebra F F']
  [Algebra k F'] [IsScalarTower k K F'] [IsScalarTower k F F'],
  IsFunField k F → IsFunField K F' → IsConstantFieldExtension k F K F' → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 →
    Finite (Pic0Tors k F N) →
      Finite (Pic0Tors K F' N) ∧ Nat.card (Pic0Tors K F' N) ≤ Nat.card (Pic0Tors k F N)

section De

variable {k F K F' : Type u} [Field k] [Field F] [Field K] [Field F'] [Algebra k K]
  [Algebra K F'] [Algebra F F']

noncomputable def PointFieldDegree (Q : HPlace K F') : ℕ :=
  Module.finrank (IntermediateField.adjoin k {c : K | ∃ f : F, IsValueAtPlace Q (algebraMap F F' f) c}) K

end De

def DivisorHeightLemma : Prop := ∀ (k F K F' : Type u) [Field k] [IsAlgClosed k] [Field F] [Field K]
  [Field F'] [Algebra k F] [Algebra k K] [Algebra K F'] [Algebra F F'] [Algebra k F']
  [IsScalarTower k K F'] [IsScalarTower k F F'],
  IsFunField k F → IsFunField k K → IsConstantFieldExtension k F K F' → ∀ g : ℕ, IsGenus k F g →
  ∀ (Q : Fin g → HPlace K F') (P : HPlace K F') (C : HDiv K F') (a b : ℕ) (f : F'),
    (∀ i, (Q i).deg = 1) → Function.Injective Q → P.deg = 1 →
    Module.finrank K (LSp (∑ i, Finsupp.single (Q i) (1 : ℤ))) = 1 →
    (∀ V ∈ C.support, V.deg = 1 ∧ PointFieldDegree (k := k) (F := F) V = 0) → f ≠ 0 →
    IsDivOf K F' f (a • ∑ i, Finsupp.single (Q i) (1 : ℤ) - (b : ℤ) • Finsupp.single P 1 - C) →
      a ^ 2 * ∑ i, PointFieldDegree (k := k) (F := F) (Q i) ≤ g * b ^ 2 * PointFieldDegree (k := k) (F := F) P

def PicTorsionCardOfPerfectPairing : Prop :=
  Pic0DivisiblePrimeToChar.{u} → PicTorsionFinite.{u} → PicTorsionStableConstExt.{u} → WeilPairingPerfect₂.{u} → DivisorHeightLemma.{u} → Pic0TorsionCard.{u}

end V
end PadicSections
