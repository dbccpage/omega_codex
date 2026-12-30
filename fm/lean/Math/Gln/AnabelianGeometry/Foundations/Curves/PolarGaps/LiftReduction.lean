import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.Defs
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def IsRiemannRochGenus (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] (g : ℕ) : Prop :=
  ∀ D : HDiv Ω F, 2 * (g : ℤ) - 1 ≤ D.deg → (Module.finrank Ω (LSp D) : ℤ) = D.deg + 1 - g
def PivotMaximumPrinciple : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r) a, IsRegularOffDiscs X a → X.e a 0 0 = 0 → ∀ ε : ℝ, 0 ≤ ε →
    (∀ p ∈ PivotSet X, ‖po (X.e a) p‖ ≤ ε) → ∀ j n, ‖X.e a j n‖ ≤ ε
def IntegralClosureFinitelyGenerated : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F),
  ∀ u, u = M.t ∨ u = M.t⁻¹ → ∃ (N : ℕ) (z : Fin N → F), (∀ s, z s ∈ IntegralOverChart b u) ∧
    ∀ a ∈ IntegralOverChart b u, ∃ p : Fin N → Polynomial b.O, a = ∑ s, (p s).eval₂ (ArtinSchreierPicard.up b.O) u * z s
def ReductionLiftBoundedPole : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F),
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ a ∈ IntegralOverChart b M.t,
    (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.red w.1 (M.t⁻¹ ^ m * a) ∈ w.2.1) →
      ∃ f, M.IsIntegralOnAllComponents f ∧ (∀ i, M.red i f = M.red i a) ∧ ∀ P : HPlace Ω F, (M.t ∈ P.1 → f ∈ P.1) ∧ (M.t ∉ P.1 → M.t⁻¹ ^ m * f ∈ P.1)
def GenusLeNumberOfGaps : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r), (PivotSet X)ᶜ.Finite →
    ∀ g, IsRiemannRochGenus Ω F g → g ≤ (PivotSet X)ᶜ.ncard
def PolarFunctionsAtPivots : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r), (PivotSet X)ᶜ.Finite →
    (∀ a, IsRegularOffDiscs X a → X.e a 0 0 = 0 → ∀ ε : ℝ, 0 ≤ ε → (∀ p ∈ PivotSet X, ‖po (X.e a) p‖ ≤ ε) → ∀ j n, ‖X.e a j n‖ ≤ ε) →
    (∀ g, IsRiemannRochGenus Ω F g → g ≤ (PivotSet X)ᶜ.ncard) →
    ∀ p ∈ PivotSet X, ∃ f, IsRegularOffDiscs X f ∧ HasFinitePolarPart X f ∧ (∀ j i, X.e f j i ∈ IntegerSubring₃ k) ∧ (∀ j i, ‖X.e f j i‖ ≤ 1) ∧
      po (X.e f) p = 1 ∧ ∀ p' ∈ PivotSet X, PolarIndexOrder p < PolarIndexOrder p' → po (X.e f) p' = 0
theorem pivotLift_isAwayFromConstantTerms (hMP : PivotMaximumPrinciple) (hF : FinitelyManyGaps) (hC : GenusLeNumberOfGaps) (hE : PolarFunctionsAtPivots) : PivotLift := by
  intro l _ Ω κ F _ _ _ _ b M k τ hG r X p hp
  exact hE l Ω κ F b M k τ hG r X (hF l Ω κ F b M k τ hG r X) (hMP l Ω κ F b M k τ hG r X)
    (hC l Ω κ F b M k τ hG r X (hF l Ω κ F b M k τ hG r X)) p hp
end PadicSections.G.LocalCurveModels
