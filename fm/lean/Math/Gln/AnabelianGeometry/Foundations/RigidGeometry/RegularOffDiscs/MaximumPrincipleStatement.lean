import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.PivotGapReduction
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def MaximumPrincipleOffDiscs : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r) a, IsRegularOffDiscs X a → (∀ j n, ‖X.e a j n‖ ≤ 1) →
    (∀ p, ‖po (X.e a) p‖ < 1) → ∃ c : Ω, ∀ j n, ‖X.e a j n - (if n = 0 then b.j c else 0)‖ < 1
end PadicSections.G.LocalCurveModels
