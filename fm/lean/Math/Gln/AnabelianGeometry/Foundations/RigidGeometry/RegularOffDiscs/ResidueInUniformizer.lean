import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.ResidueReduction
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def ResidueFromExpansionTwoOrders : Prop := ∀ (k F : Type) [Field k] [CharZero k] [Field F] [Algebra k F] (V : HPlace k F)
  (ρ : KaehlerDifferential k F →ₗ[k] k), PadicSections.V.IsResidueMapAt V ρ → ∀ t : F, IsUnif V t → ∀ (a a' : F) (c c' : ℤ → k) (N N' : ℕ),
    (∀ m : ℕ, ∃ y ∈ V.1, t ^ N * a - ∑ n ∈ Finset.range m, algebraMap k F (c ((n : ℤ) - N)) * t ^ n = t ^ m * y) →
    (∀ m : ℕ, ∃ y ∈ V.1, t ^ N' * a' - ∑ n ∈ Finset.range m, algebraMap k F (c' ((n : ℤ) - N')) * t ^ n = t ^ m * y) →
    (∀ n < -(N : ℤ), c n = 0) → (∀ n < -(N' : ℤ), c' n = 0) →
    ρ (a • KaehlerDifferential.D k F a') = ∑ᶠ i : ℤ, (i : k) * (c (-i) * c' i)
end PadicSections.G.LocalCurveModels
