import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.ClassificationStatement

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SmoothCurveOrGraphOfGroups : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker),
    IsClosedSurfaceGroupExtension₂ p π α β → CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π → ProfiniteSurfaceLocalTheorem.H2E p π (ProfiniteSurfaceLocalTheorem.tp α) (ProfiniteSurfaceLocalTheorem.tp β) →
    Xor' (ProfiniteSurfaceGroupLocal.IsQuotE p π.ker.subtype π (nl π.ker) g True) (∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), LeglessNodalConclusion p π g G)

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
