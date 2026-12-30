import Gln.AnabelianGeometry.Foundations.PadicGroups.NonscalarKernel.Statement

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Grp
variable (p : ℕ) [Fact p.Prime] {AA : Type} [Ring AA] [Algebra ℤ_[p] AA]

def IsDivisibleByPrimePow (k : ℕ) (Y : AA) : Prop := ∃ y : AA, Y = ((p : ℤ_[p]) ^ k) • y

def IsPadicLog (g : AA) (X : AA) : Prop := ∀ m : ℕ, IsDivisibleByPrimePow p (2 * m) (g ^ (p ^ m) - 1 - ((p : ℤ_[p]) ^ m) • X)

def LL (Ga : Subgroup AAˣ) : Set AA :=
  {X | ∃ (g : ℕ → AAˣ) (c : ℕ → ℕ), (∀ m, g m ∈ Ga) ∧ Filter.Tendsto c Filter.atTop Filter.atTop ∧
    ∀ m, IsDivisibleByPrimePow p (m + c m) ((g m : AA) - 1 - ((p : ℤ_[p]) ^ m) • X)}

end Grp

def CompactGroupLogLieLattice : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (AA : Type) [Ring AA] [Algebra ℤ_[p] AA] [Module.Free ℤ_[p] AA]
    [Module.Finite ℤ_[p] AA] [TopologicalSpace AA] [IsModuleTopology ℤ_[p] AA]
    (Ga : Subgroup AAˣ), IsCompact ((fun g : AAˣ => (g : AA)) '' (Ga : Set AAˣ)) →
    ((0 : AA) ∈ LL p Ga ∧
      (∀ X ∈ LL p Ga, ∀ Y ∈ LL p Ga, X + Y ∈ LL p Ga ∧ X * Y - Y * X ∈ LL p Ga) ∧
      (∀ a : ℤ_[p], ∀ X ∈ LL p Ga, a • X ∈ LL p Ga)) ∧
    (∀ u : AAˣ, (∀ g ∈ Ga, u * g * u⁻¹ ∈ Ga) → ∀ X ∈ LL p Ga, (u : AA) * X * (↑u⁻¹ : AA) ∈ LL p Ga) ∧
    (∀ g : AA, IsDivisibleByPrimePow p 2 (g - 1) → ∀ X Y : AA, IsPadicLog p g X → IsPadicLog p g Y → X = Y) ∧
    (∀ g : AA, IsDivisibleByPrimePow p 2 (g - 1) → IsPadicLog p g 0 → g = 1) ∧
    (∀ g ∈ Ga, IsDivisibleByPrimePow p 2 ((g : AA) - 1) → ∃ X ∈ LL p Ga, IsPadicLog p (g : AA) X) ∧
    ∃ m₀ : ℕ, ∀ X ∈ LL p Ga, ∃ k ∈ Ga, IsDivisibleByPrimePow p 2 ((k : AA) - 1) ∧
      IsPadicLog p (k : AA) (((p : ℤ_[p]) ^ m₀) • X)

def LieProjectionObstruction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F F0 : Type) [Field F] [Algebra ℚ_[p] F] [Field F0] [Algebra ℚ_[p] F0]
    (n : ℕ) (gg : LieSubalgebra ℚ_[p] (Matrix (Fin n) (Fin n) F))
    (pr : gg →ₗ⁅ℚ_[p]⁆ Matrix (Fin 2) (Fin 2) F0),
    (∃ X : gg, pr X = !![0, 1; 0, 0]) → (∃ X : gg, pr X = !![0, 0; 1, 0]) →
    ∀ K' : Set (Matrix.GeneralLinearGroup (Fin n) F),
    (∀ k ∈ K', ∀ X : gg, ∃ hX : (k : Matrix (Fin n) (Fin n) F) * X * (↑k⁻¹ : Matrix (Fin n) (Fin n) F) ∈ gg,
      pr ⟨_, hX⟩ = pr X) →
    (∀ Z : Submodule F (Fin n → F), (∀ k ∈ K', ∀ z ∈ Z, (k : Matrix (Fin n) (Fin n) F).mulVec z ∈ Z) →
      ∃ Z' : Submodule F (Fin n → F), IsCompl Z Z' ∧ ∀ X : gg, ∀ z ∈ Z',
        (X : Matrix (Fin n) (Fin n) F).mulVec z ∈ Z') →
    (∀ c : Matrix (Fin n) (Fin n) F, (∀ k ∈ K', c * (k : Matrix (Fin n) (Fin n) F) =
        (k : Matrix (Fin n) (Fin n) F) * c) → ∀ X : gg, c * (X : Matrix (Fin n) (Fin n) F) =
        (X : Matrix (Fin n) (Fin n) F) * c) →
    False

def GroupLieImplication : Prop := CompactGroupLogLieLattice → LieProjectionObstruction → NonscalarKernelOverFractionField

end Hzk
end G
end PadicSections
