import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.PivotGapReduction
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section D1ESp
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
variable {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}
def PolarIndexOrder (p : PolarIndex r) : ℕ := p.2 * (r + 1) + p.1.val
def PivotSet (X : DiscExpansionDatum M k τ r) : Set (PolarIndex r) := {p | ∃ a, IsRegularOffDiscs X a ∧ (∀ j n, ‖X.e a j n‖ ≤ 1) ∧
  ‖po (X.e a) p‖ = 1 ∧ ∀ p', PolarIndexOrder p < PolarIndexOrder p' → ‖po (X.e a) p'‖ < 1}
end D1ESp
def FinitelyManyGaps : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r), (PivotSet X)ᶜ.Finite
def PivotLift : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r), ∀ p ∈ PivotSet X, ∃ g, IsRegularOffDiscs X g ∧ HasFinitePolarPart X g ∧
    (∀ j i, X.e g j i ∈ IntegerSubring₃ k) ∧ (∀ j i, ‖X.e g j i‖ ≤ 1) ∧ po (X.e g) p = 1 ∧
    ∀ p' ∈ PivotSet X, PolarIndexOrder p < PolarIndexOrder p' → po (X.e g) p' = 0
end PadicSections.G.LocalCurveModels
