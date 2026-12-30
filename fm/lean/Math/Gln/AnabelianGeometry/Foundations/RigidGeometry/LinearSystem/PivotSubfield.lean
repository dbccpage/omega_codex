import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.KernelProjection
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
def PivotFamilyOverSubfield : Prop := ∀ (Ph : Type) [Field Ph] (k₂ : Subfield Ph) (n p : ℕ) (V : Submodule Ph (Fin n → Ph)) (c : Fin p → Fin n → Ph) (π : Fin p → Fin n),
  Submodule.span Ph (Set.range c) = V → (∀ i i', c i (π i') = if i = i' then 1 else 0) →
    V ≤ Submodule.span Ph {y | y ∈ V ∧ ∀ q, y q ∈ k₂} → ∀ i q, c i q ∈ k₂
end PadicSections.G.LocalCurveModels.Q
