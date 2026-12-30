import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.ConverseStatement

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ClosedTheoremAsEquivalence : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker),
    IsClosedSurfaceGroupExtension₂ p π α β → (IsClosedSurfaceExtensionInertiaOnH2 p π α β ↔ ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), LeglessNodalConclusion p π g G)
def ClosedProfiniteNodalExistsGenus : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (g : ℕ), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → 2 ≤ g →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (α β : Fin g → π.ker) (G : CuspidalGraphOfGroups π.ker g 0),
      IsClosedSurfaceExtensionInertiaOnH2 p π α β ∧ LeglessNodalConclusion p π g G ∧ Can p π (nl π.ker) G

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
