import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

def Nf0Cyc : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (H0 H1 : Subgroup (HE.GK K)),
    IsOpen (H1 : Set (HE.GK K)) → H1 ≤ H0 → (∀ g ∈ H0, ∀ x ∈ H1, g * x * g⁻¹ ∈ H1) →
    ∀ h ∈ H0, (∀ g ∈ H0, ∃ k : ℤ, h ^ k * g ∈ H1) →
    ∀ T : Set (ValuationSubring K), T.Finite →
    ∃ w : ValuationSubring (HE.Cl K), w ≠ ⊤ ∧ HE.below w ∉ T ∧ ∃ x ∈ H0, HE.FrobAt x w ∧
      ∃ j : ℕ, 1 ≤ j ∧ h⁻¹ * x ^ j ∈ H1

end G
end PadicSections
