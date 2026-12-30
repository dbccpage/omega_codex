import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.IntermediateStatements

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)

def on_Uni (l : ℕ) : Prop := ∀ O O' : ValuationSubring (Kb ℚ), (l : Kb ℚ) ∈ O.nonunits → (l : Kb ℚ) ∈ O'.nonunits →
    ∃ σ ∈ Hmu ℚ l, ∀ z : Kb ℚ, z ∈ O ↔ σ z ∈ O'

end AbsoluteGrothendieck.ThricePuncturedLine
