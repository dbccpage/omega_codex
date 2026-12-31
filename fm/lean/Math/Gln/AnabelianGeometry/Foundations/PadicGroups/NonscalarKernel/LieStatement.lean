import Gln.AnabelianGeometry.Foundations.PadicGroups.NonscalarKernel.LogarithmLatticeDefs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def LieProjectionObstructionFinite : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F F0 : Type) [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
    [Field F0] [Algebra ℚ_[p] F0]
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

def GroupLieImplicationFinite : Prop := CompactGroupLogLieLattice → LieProjectionObstructionFinite → NonscalarKernelOverFractionField

end Hzk
end G
end PadicSections
