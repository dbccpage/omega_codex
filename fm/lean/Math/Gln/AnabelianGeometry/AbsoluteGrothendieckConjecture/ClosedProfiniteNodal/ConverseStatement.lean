import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups E1 Cvs)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
open AbsoluteGrothendieck.NodalCurveGraphOfGroups (Dat Real)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ClosedNodalConverse : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker)
    (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), IsClosedSurfaceGroupExtension₂ p π α β → LeglessNodalConclusion p π g G → IsClosedSurfaceExtensionInertiaOnH2 p π α β ∧ Can p π (nl π.ker) G
def NodalExtensionExistsOfDatum : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k : ℕ) (S : NodalGraphShape k 0) (δ : Dat p Γ S) (ε : ℕ+ → Qb p),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → IsStableConnectedShape S → δ.IsProfiniteNodalDatum → IsCompatiblePrimitiveRootSystem₃ ε →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker)
      (A : Grd π.ker S) (C : Cvs A.gr), IsClosedSurfaceGroupExtension₂ p π α β ∧ LeglessNodalConclusion p π g A.gr ∧ E1 A.gr = ⊤ ∧ Real A C ε δ
def ClosedProfiniteNodalExists : Prop := p ≠ 2 → ∀ Γ : Subgroup (padicAbsGaloisGroup p), IsOpen (Γ : Set (padicAbsGaloisGroup p)) →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (α β : Fin 2 → π.ker) (G : CuspidalGraphOfGroups π.ker 3 0),
      IsClosedSurfaceExtensionInertiaOnH2 p π α β ∧ LeglessNodalConclusion p π 2 G ∧ Can p π (nl π.ker) G

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
