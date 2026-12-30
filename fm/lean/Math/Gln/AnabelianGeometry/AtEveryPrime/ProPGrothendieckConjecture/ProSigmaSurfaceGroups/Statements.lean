import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Statements
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.ProSigmaSurfaceGroups

noncomputable section

namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

def aLVAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ)
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {g : ℕ} (a b : Fin g → Q), SurfaceLevelProPQuotientsAtEveryPrime p P Q F a b

end ProPGrothendieck.ProSigmaSurfaceGroups
