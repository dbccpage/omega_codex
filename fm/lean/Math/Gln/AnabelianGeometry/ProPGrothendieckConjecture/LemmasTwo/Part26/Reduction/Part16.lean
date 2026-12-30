import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part15

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)
def DiscPointValues : Prop := ForallFunctionFieldWithSubfield fun p _ F _ _ u L => ∀ a ∈ Bd u L, ∀ V (c : Qb p), IsPlaceTrivialOnConstants (Qb p) V → ‖c‖ ≤ 1 → V.valuation (u - algebraMap _ F c) < 1 → ∃ b : Qb p, ‖b‖ ≤ 1 ∧ V.valuation (a - algebraMap _ F b) < 1
def ZeroCountStableAndBoundedBelow : Prop := ForallFunctionFieldWithSubfield fun p _ F _ _ u L => ∀ a₀ ∈ Bd u L, ∃ (N : ℕ), ∃ μ > (0 : ℝ), ∀ a ∈ Bd u L, (∀ w, LiesOverDiscBoundary p w u → w (a - a₀) < w a₀) → (∀ w r, LiesOverDiscRadiusGe p w u r → μ * r ^ N ≤ w a) ∧
  ∃ c : Fin N → Qb p, ∀ V (b : Qb p), IsPlaceTrivialOnConstants (Qb p) V → ‖b‖ ≤ 1 → V.valuation (u - algebraMap _ F b) < 1 → V.valuation a < 1 → ∃ j, b = c j
def OfQ : Prop := DiscPointValues ∧ (H1 → ZeroCountStableAndBoundedBelow) ∧ (H1 → H4 → H6 → RemovingPoles → InertiaFieldSmooth → DiscPointValues → ZeroCountStableAndBoundedBelow → ZeroFreeDiscExists)
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
