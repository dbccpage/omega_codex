import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement02

namespace AbsoluteGrothendieck.PuncturedLineInertia
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

def LocalTheoremGenusZeroSplit : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (n : ℕ) (α β : Fin 0 → F) (x : Fin n → F),
    MarkedGaloisHypotheses p H0 F ρ α β x → Ext p ρ1 ρ x → 3 ≤ n → NoStableNoncuspidalProcyclic p ρ1 x → IsLine1 p ρ1 x

end AbsoluteGrothendieck.PuncturedLineInertia
