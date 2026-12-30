import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.LiftReduction
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def PolarFunctionsGivenPoints : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r) Q, IsDiscPlaceParametrization X Q → (PivotSet X)ᶜ.Finite →
    (∀ a, IsRegularOffDiscs X a → X.e a 0 0 = 0 → ∀ ε : ℝ, 0 ≤ ε → (∀ p ∈ PivotSet X, ‖po (X.e a) p‖ ≤ ε) → ∀ j n, ‖X.e a j n‖ ≤ ε) →
    (∀ g, IsRiemannRochGenus Ω F g → g ≤ (PivotSet X)ᶜ.ncard) →
    ∀ p ∈ PivotSet X, ∃ f, IsRegularOffDiscs X f ∧ HasFinitePolarPart X f ∧ (∀ j i, X.e f j i ∈ IntegerSubring₃ k) ∧ (∀ j i, ‖X.e f j i‖ ≤ 1) ∧
      po (X.e f) p = 1 ∧ ∀ p' ∈ PivotSet X, PolarIndexOrder p < PolarIndexOrder p' → po (X.e f) p' = 0
def PivotLiftGivenPoints : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r) Q, IsDiscPlaceParametrization X Q → ∀ p ∈ PivotSet X, ∃ g, IsRegularOffDiscs X g ∧ HasFinitePolarPart X g ∧
    (∀ j i, X.e g j i ∈ IntegerSubring₃ k) ∧ (∀ j i, ‖X.e g j i‖ ≤ 1) ∧ po (X.e g) p = 1 ∧
    ∀ p' ∈ PivotSet X, PolarIndexOrder p < PolarIndexOrder p' → po (X.e g) p' = 0
theorem pivotLiftGivenPoints_isAwayFromConstantTerms (hMP : PivotMaximumPrinciple) (hF : FinitelyManyGaps) (hC : GenusLeNumberOfGaps) (hE : PolarFunctionsGivenPoints) : PivotLiftGivenPoints := by
  intro l _ Ω κ F _ _ _ _ b M k τ hG r X Q hQ p hp
  exact hE l Ω κ F b M k τ hG r X Q hQ (hF l Ω κ F b M k τ hG r X) (hMP l Ω κ F b M k τ hG r X)
    (hC l Ω κ F b M k τ hG r X (hF l Ω κ F b M k τ hG r X)) p hp
end PadicSections.G.LocalCurveModels
