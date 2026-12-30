import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.DivisorClasses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.PicardTorsion

universe u

namespace PadicSections
namespace V

open B

def IsAlgebraicOverRat (k : Type u) [Field k] : Prop :=
  CharZero k ∧ ∀ x : k, ∃ n : ℕ, 0 < n ∧ IsIntegral ℤ ((n : k) * x)

def IsAlgebraicOverFiniteField (k : Type u) [Field k] : Prop := ∀ x : k, IsIntegral ℤ x

def IsAlgebraicOverPrimeField (k : Type u) [Field k] : Prop := IsAlgebraicOverRat k ∨ IsAlgebraicOverFiniteField k

def PicTorsionCardOverPrimeClosure : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsAlgebraicOverPrimeField k → IsFunField k F → ∀ g : ℕ, IsGenus k F g → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 →
    Finite (Pic0Tors k F N) ∧ Nat.card (Pic0Tors k F N) = N ^ (2 * g)

def PicTorsionConstExtInjective : Prop := ∀ (k F K F' : Type u) [Field k] [IsAlgClosed k] [Field F] [Field K]
  [IsAlgClosed K] [Field F'] [Algebra k F] [Algebra k K] [Algebra K F'] [Algebra F F']
  [Algebra k F'] [IsScalarTower k K F'] [IsScalarTower k F F'],
  IsFunField k F → IsFunField K F' → IsConstantFieldExtension k F K F' → ∀ N : ℕ,
    ∃ φ : Pic0Tors k F N →+ Pic0Tors K F' N, Function.Injective φ

def PicTorsionCardConstExt : Prop := ∀ (k F K F' : Type u) [Field k] [IsAlgClosed k] [Field F] [Field K]
  [IsAlgClosed K] [Field F'] [Algebra k F] [Algebra k K] [Algebra K F'] [Algebra F F']
  [Algebra k F'] [IsScalarTower k K F'] [IsScalarTower k F F'],
  IsAlgebraicOverPrimeField k → IsFunField k F → IsFunField K F' → IsConstantFieldExtension k F K F' → ∀ g : ℕ, IsGenus k F g →
    ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 →
      Finite (Pic0Tors K F' N) ∧ Nat.card (Pic0Tors K F' N) = N ^ (2 * g)

def PicTorsionStructureConstExt : Prop := ∀ (k F K F' : Type u) [Field k] [IsAlgClosed k] [Field F] [Field K]
  [IsAlgClosed K] [Field F'] [Algebra k F] [Algebra k K] [Algebra K F'] [Algebra F F']
  [Algebra k F'] [IsScalarTower k K F'] [IsScalarTower k F F'],
  IsAlgebraicOverPrimeField k → IsFunField k F → IsFunField K F' → IsConstantFieldExtension k F K F' → ∀ g : ℕ, IsGenus k F g →
    ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 → Nonempty (Pic0Tors K F' N ≃+ (Fin (2 * g) → ZMod N))

def CurveAutFinite : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsAlgebraicOverFiniteField k → IsFunField k F → ∀ g : ℕ, IsGenus k F g → 2 ≤ g → Finite (F ≃ₐ[k] F)

def CurveAutStabilizerFinite : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsAlgebraicOverFiniteField k → IsFunField k F → ∀ g : ℕ, IsGenus k F g → 1 ≤ g → ∀ V : HPlace k F,
    {σ : F ≃ₐ[k] F | ∀ a : F, a ∈ V.1 ↔ σ a ∈ V.1}.Finite

def PicTorsionCardConstExtOfCard : Prop := PicTorsionCardOverPrimeClosure.{u} → PicTorsionStableConstExt.{u} → PicTorsionConstExtInjective.{u} → PicTorsionCardConstExt.{u}

def PicTorsionStructureOfCard : Prop := TorsionStructureOfCard.{u} → PicTorsionCardConstExt.{u} → PicTorsionStructureConstExt.{u}

end V
end PadicSections
