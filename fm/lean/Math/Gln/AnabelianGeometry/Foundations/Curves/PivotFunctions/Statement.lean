import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GapCount.Defs
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def PivotWitnessSmallCoeffs : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r), ∀ p ∈ PivotSet X, ∃ a, IsRegularOffDiscs X a ∧ (∀ j n, ‖X.e a j n‖ ≤ 1) ∧
    ‖po (X.e a) p‖ = 1 ∧ (∀ p', PolarIndexOrder p < PolarIndexOrder p' → ‖po (X.e a) p'‖ < 1) ∧ ∀ q ∈ PivotSet X, q ≠ p → ‖po (X.e a) q‖ < 1
def ClearPolesInDiscs : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r) a, IsRegularOffDiscs X a → (∀ j n, ‖X.e a j n‖ ≤ 1) →
    ∃ a', a' ∈ IntegralOverChart b M.t ∧ M.IsIntegralOnAllComponents a' ∧ ∀ j n, ‖X.e a' j n - X.e a j n‖ < 1
def SmallPolarReductionRegular : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r) (m : ℕ) a, a ∈ IntegralOverChart b M.t → (∀ j n, ‖X.e a j n‖ ≤ 1) →
    (∀ p : PolarIndex r, m * DiscOrderInverseParameter X p.1 < p.2 + 1 → ‖po (X.e a) p‖ < 1) →
    ∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.red w.1 (M.t⁻¹ ^ m * a) ∈ w.2.1
def EqualReductionCongruentExpansion : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r) f a, M.IsIntegralOnAllComponents f → M.IsIntegralOnAllComponents a → (∀ i, M.red i f = M.red i a) →
    ∀ j n, ‖X.e f j n - X.e a j n‖ < 1
end PadicSections.G.LocalCurveModels
