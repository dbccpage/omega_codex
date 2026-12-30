import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.EqualClasses

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

def SUnitRootsInTower : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k] (S : Set (HPlace k (RatFunc k))) (y : LineTowerField k l S) (e : ℕ), (l : k) ≠ 0 →
  (∀ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S, ¬ twOverSet k (RatFunc k) S _ W.1 → W.1.valuation y = 1) → ∃ z : LineTowerField k l S, z ^ l ^ e = y

end PuncturedLineSections
end G
end PadicSections
