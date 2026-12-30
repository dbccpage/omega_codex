import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.DenseActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.UnramifiedQuotientStatement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Specialise

inductive SolvableBelow {G : Type} [Group G] [TopologicalSpace G] (n : ℕ) (O : Subgroup G) :
    Subgroup G → Prop
  | refl : SolvableBelow n O O
  | step {H H' : Subgroup G} (k : ℕ) : SolvableBelow n O H → H' ≤ H → IsOpen (H' : Set G) →
      (∀ a ∈ H, ∀ b ∈ H, a * b * a⁻¹ * b⁻¹ ∈ H') → (∀ a ∈ H, a ^ n ^ k ∈ H') → SolvableBelow n O H'

def DecompositionSurjects : Prop :=
  ∀ (κ Ω Q : Type) [Field κ] [CharZero κ] [IsAlgClosed κ] [Field Ω] [Algebra κ Ω] [IsAlgClosed Ω]
    [Group Q] [TopologicalSpace Q] (M : IntermediateField κ Ω) (h : ProPGrothendieck.Ge M →* Q) (O : Subgroup Q),
    ProPGrothendieck.Cv M ∅ → Continuous h → ProPGrothendieck.NuS M ∅ Set.univ ≤ h.ker → IsOpen (O : Set Q) →
    ∃ (x : Ω) (c : Finset κ), Transcendental κ x ∧
      ∀ (A : ValuationSubring κ) (R : ValuationSubring Ω) (n : ℕ) (H : Subgroup Q),
        (c : Set κ) ⊆ A → PadicSections.V.ClosedRk1 κ A → ProPGrothendieck.SurfaceActionWeightCriterion.LiesOverGaussPoint A x R → R.valuation n = 1 →
        SolvableBelow n O H → ∀ u, h u ∈ O → ∃ d : ProPGrothendieck.Ge M, ProPGrothendieck.SurfaceActionWeightCriterion.PreservesValuationSubring₃ d.1 R ∧ h (d⁻¹ * u) ∈ H

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Specialise
