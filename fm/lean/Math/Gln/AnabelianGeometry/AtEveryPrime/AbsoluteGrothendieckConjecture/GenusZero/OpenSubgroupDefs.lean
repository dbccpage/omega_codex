import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.OpenSubgroupDefs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.L0
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def GenusZeroLocalTheoremSplitAtEveryPrime : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (n : ℕ) (α β : Fin 0 → F) (x : Fin n → F),
    MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → Ext p ρ1 ρ x → HasHodgeTateHomology ρ1 → 3 ≤ n → NoStableNoncuspidalProcyclic p ρ1 x → IsLine1 p ρ1 x

end

end AbsoluteGrothendieck.L0
