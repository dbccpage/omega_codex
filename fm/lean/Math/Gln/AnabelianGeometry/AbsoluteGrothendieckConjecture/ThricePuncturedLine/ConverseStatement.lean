import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.Statement

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps)
open AbsoluteGrothendieck.L0 (Qb)
variable (l : ℕ) [Fact l.Prime]

def ThreePointLineConverse : Prop := l ≠ 2 → ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ ℚ) (x : Fin 3 → pr.ker) (ι : Kb ℚ →+* Qb l)
    (ε : ℕ+ → Kb ℚ) (h : ℤ_[l]ˣ), Continuous pr → Eps ε → IsProLTripodExtension l pr x ε h → G1E l pr ι
omit [Fact l.Prime] in
def CompatibleRootsOfUnityExist : Prop := ∃ ε : ℕ+ → Kb ℚ, Eps ε

end AbsoluteGrothendieck.ThricePuncturedLine
