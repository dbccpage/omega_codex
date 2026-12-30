import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.FaithfulPart

namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.SenTheoryCharts
def SL : Prop := ForallSubgroupsAndVertexData fun p _ X H v => ∀ (w : X.Ω) (n : ℕ), n ≠ 0 → w ^ n = v.y → X.ev v.V w = 1 → (∀ W ∈ v.P, v.y ∈ W ∧ (‖X.ev W v.y - 1‖ * p ≤ ‖(n : Qb p)‖ ∨ ¬ p ∣ n ∧ ‖X.ev W v.y - 1‖ < 1)) →
  ∃ b, PadicSimpsonCocycles.IsSheetOverDisc X v.t ∅ {s ∈ H | s w = w} v.V v.ρ b ∧ ∀ W, W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X v.t v.V v.ρ b ↔ W ∈ v.P ∧ ‖X.ev W w - 1‖ * ‖(n : Qb p)‖ ≤ ‖X.ev W v.y - 1‖
end ProPGrothendieck.CurvesOverTowers
