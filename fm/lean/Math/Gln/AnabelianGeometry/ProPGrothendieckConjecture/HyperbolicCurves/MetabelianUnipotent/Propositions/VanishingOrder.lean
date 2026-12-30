import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.NormalizedRows

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
def ForAllVanishingOrderData (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p), X.Ω → Set (Qb p) → Subgroup X.Au → X.ValuationRings → Qb p → Set X.ValuationRings → (X.Au → ℂ_[p]) → (X.Au → ℂ_[p]) → (X.ValuationRings → ℂ_[p]) → ℕ → ℝ → Prop) : Prop :=
  ForAllClosedCurveFields fun p _ X => ∀ t B (J : Subgroup X.Au) V ρ b (ψ c : X.Au → ℂ_[p]) (s : X.ValuationRings → ℂ_[p]) (j : ℕ) (M : ℝ), IsSheetOverDisc X t B J V ρ b → J ≤ X.PointwiseFixingSubgroup {t} → IsUnramifiedContinuousRep X t B J (fun g => !![ψ g, c g; 0, 1]) → (∀ W, s W = (X.ev W t - X.ev V t : Qb p)) →
    (∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ‖th X t (fun g => !![ψ g]) W 0 0‖ ≤ M * ‖s W‖ ^ (j + 1) ∧ ‖cr X t ψ c W‖ ≤ M * ‖s W‖ ^ j) → T p X t B J V ρ (PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) ψ c s j M
def LeadingCoefficientEstimate : Prop := ForAllVanishingOrderData fun p _ X t _ J _ ρ D ψ c s j M => ∀ ε : ℝ, ‖ρ‖ ≤ 1 → (∀ g ∈ J, ‖ψ g - 1‖ ≤ ε ∧ ‖c g‖ ≤ 1) → ∃ L : ℂ_[p], ∀ W ∈ D, ‖cr X t ψ c W - L * s W ^ j‖ ≤ p ^ 12 * M * max (max ε ‖ρ‖) (‖s W‖ / ‖ρ‖) * ‖s W‖ ^ j
def VanishingOrderRises : Prop := ForAllVanishingOrderData fun p _ X t B J V ρ D ψ c s j M => (∀ g ∈ J, ‖ψ g - 1‖ * p ^ 12 ≤ 1) → (∀ δ > (0 : ℝ), ∃ (J' : Subgroup X.Au) (ρ' : _) (b' : _), J' ≤ J ∧ AutomorphismCondition X (· ∈ J') ∧ IsSheetOverDisc X t B J' V ρ' b' ∧ ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ' b', ‖cr X t ψ c W‖ ≤ δ * ‖s W‖ ^ j) →
  ∀ W ∈ D, ‖cr X t ψ c W‖ * ‖ρ‖ ≤ M * ‖s W‖ ^ (j + 1)
def VanishingOrderImplication : Prop := LeadingCoefficientEstimate → VanishingOrderRises → B9 → J3
end ProPGrothendieck.HyperbolicCurves
