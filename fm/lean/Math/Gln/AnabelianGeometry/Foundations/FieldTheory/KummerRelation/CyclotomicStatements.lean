import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Statements

namespace PadicSections
namespace G

def ConstantLevelSubgroup (ka K : Type) [Finite ka] [Field K] (l m : ℕ) : Subgroup (Gal ka K l) where
  carrier := {g | ∀ x : M ka K l, x ^ (Nat.card ka ^ m) = x → g x = x}
  mul_mem' := by
    intro g h hg hh x hx
    show g (h x) = x
    rw [hh x hx, hg x hx]
  one_mem' := by
    intro x _
    rfl
  inv_mem' := by
    intro g hg x hx
    show g.symm x = x
    rw [AlgEquiv.symm_apply_eq]
    exact (hg x hx).symm

def ConstantsMemTower : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    ∀ x : AlgebraicClosure K, x ∈ constSet ka (AlgebraicClosure K) → x ∈ M ka K l

def ConstantActionIsFrobeniusPower : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    ∀ m : ℕ, 1 ≤ m → ∀ g : Gal ka K l, ∃ j : ℕ,
      ∀ x : M ka K l, x ^ (Nat.card ka ^ m) = x → g x = x ^ (Nat.card ka ^ j)

def TowerFrobeniusLiftExists : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    IsGalois K (M ka K l) → B.IsFunField ka K → ∃ φ : Gal ka K l, ActsAs ka K l φ 1

def ConstantLevelSubgroupOpen : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    ∀ m : ℕ, 1 ≤ m → IsOpen (ConstantLevelSubgroup ka K l m : Set (Gal ka K l))

def OpenOverDeltaContainsConstantLevel : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    IsGalois K (M ka K l) → ∀ U : Subgroup (Gal ka K l), IsOpen (U : Set (Gal ka K l)) →
      Delta ka K l ≤ U → ∃ m : ℕ, 1 ≤ m ∧ ConstantLevelSubgroup ka K l m ≤ U

def TowerRootsOfUnityCyclic : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    ∀ n : ℕ, 1 ≤ n → ∃ z₀ : M ka K l, IsPrimitiveRoot z₀ (ordCompl[ringChar ka] n) ∧
      ∀ z : M ka K l, z ^ n = 1 → ∃ i : ℕ, z = z₀ ^ i

end G
end PadicSections
