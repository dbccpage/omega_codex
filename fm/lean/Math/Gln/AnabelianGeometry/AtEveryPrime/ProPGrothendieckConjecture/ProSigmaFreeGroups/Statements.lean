import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.ProSigmaFreeGroups

noncomputable section

namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck.L0 (Qb)

def aLVAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ)
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (r : ℕ), FreeLevelProPQuotientsAtEveryPrime p P Q F r

def aGKAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ)
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (r : ℕ), ProSigmaFreeGroups.ProSigmaFreeQuotientCuspsAtEveryPrime p P Q r

end ProPGrothendieck.ProSigmaFreeGroups
