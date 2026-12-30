import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.Alternatives

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open AbsoluteGrothendieck.ClosedProfiniteNodalTheorem (IsClosedSurfaceGroupExtension₂ LeglessNodalConclusion)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def GlobalChiOnH2FromWeightsAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), HypW p π a b → W1E p π → ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (nl π.ker) → ProfiniteSurfaceLocalTheorem.H2E p π a b

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights
