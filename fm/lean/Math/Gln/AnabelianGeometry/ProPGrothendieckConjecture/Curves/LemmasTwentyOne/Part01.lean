import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open IntermediateField ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
def EllipticAuxiliaryLemma : Prop := ForAllCubicCircles fun p _ F _ _ v D L f x y X ϖ _ => (D x ∈ L → IsSmoothWithCoordinate v D L X) ∧ v (ϖ • D X * (2 * y) / D x - 1) < 1 ∧ ∀ v' : AbsoluteValue F ℝ, IsNonarchimedean v' → (∀ c : Qb p, v' (algebraMap _ F c) = ‖c‖) → IsCircleAboutOrigin v' f x y X ϖ 1 → ∀ a ∈ L, v' a = v a
def EllipticTowerStatement : Prop := ForAllCubicCircles fun p _ F _ _ v D L _ x _ X ϖ _ => D x ∈ L → ∀ ω : Qb p, ‖ω‖ ≤ 1 → ∃ W, T.L.IsDiscParameter₂ v D L W (X - algebraMap _ F ω) ∧ ∀ V, T.L.PlaceLiesInLocalDisc p W V ↔ IsPlaceTrivialOnConstants (Qb p) V ∧ ∃ c c' : Qb p, ‖c - ω‖ < 1 ∧ ‖c'‖ = ‖ϖ * c‖ ^ 2 ∧
  V.valuation (X - algebraMap _ F c) < 1 ∧ V.valuation (x⁻¹ - algebraMap _ F c') < 1
end ProPGrothendieck.CurveTowers.U.M
