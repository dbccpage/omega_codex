import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.Statement

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open AbsoluteGrothendieck.ClosedProfiniteNodalTheorem (IsClosedSurfaceGroupExtension₂ LeglessNodalConclusion)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SmoothXorCofinalNodes : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker),
    IsClosedSurfaceGroupExtension₂ p π α β → CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π → W1E p π →
    Xor (ProfiniteSurfaceGroupLocal.IsQuotE p π.ker.subtype π (nl π.ker) g True) (ClosedGroupLevels.HoldsOnCofinalNormalSubgroups π)
def SmoothXorGraphFromOpenChi : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker),
    IsClosedSurfaceGroupExtension₂ p π α β → CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π → ClosedGroupLevels.H2O p π α β →
    Xor (ProfiniteSurfaceGroupLocal.IsQuotE p π.ker.subtype π (nl π.ker) g True) (∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), LeglessNodalConclusion p π g G)
def GlobalChiOnH2FromWeights : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), HypW p π a b → W1E p π → ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (nl π.ker) → ProfiniteSurfaceLocalTheorem.H2E p π a b

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights
