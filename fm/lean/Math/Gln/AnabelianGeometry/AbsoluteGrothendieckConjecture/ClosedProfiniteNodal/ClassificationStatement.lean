import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.EquivalenceStatement

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups E1 Cvs)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.NodalSurfaceGroup (IsContinuousIsoOver)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
open AbsoluteGrothendieck.NodalCurveGraphOfGroups (ProfiniteInt₂ Dat Real)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p} in
abbrev scale₃ {Γ : Subgroup (padicAbsGaloisGroup p)} {k n : ℕ} {S : NodalGraphShape k n} (δ : Dat p Γ S) (u : ProfiniteInt₂ˣ) : Dat p Γ S :=
  ⟨δ.X, fun v : Fin (S.r + 1) => u * δ.h v, δ.s, fun (e : Fin k) (γ : Γ) => u * δ.θ e γ⟩
def GraphFixingExtensionHasDatum : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker)
    (k : ℕ) (S : NodalGraphShape k 0) (A : Grd π.ker S) (ε : ℕ+ → Qb p), IsClosedSurfaceGroupExtension₂ p π α β → LeglessNodalConclusion p π g A.gr → E1 A.gr = ⊤ → IsCompatiblePrimitiveRootSystem₃ ε →
    IsStableConnectedShape S ∧ ∃ (C : Cvs A.gr) (δ : Dat p Γ S), δ.IsProfiniteNodalDatum ∧ Real A C ε δ
def ExtensionIsoIffDataIso : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker)
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ) (α' β' : Fin g' → π'.ker)
    (k k' : ℕ) (S : NodalGraphShape k 0) (S' : NodalGraphShape k' 0) (A : Grd π.ker S) (A' : Grd π'.ker S') (ε : ℕ+ → Qb p) (C : Cvs A.gr)
    (C' : Cvs A'.gr) (δ : Dat p Γ S) (δ' : Dat p Γ S'), IsClosedSurfaceGroupExtension₂ p π α β → IsClosedSurfaceGroupExtension₂ p π' α' β' → LeglessNodalConclusion p π g A.gr →
    LeglessNodalConclusion p π' g' A'.gr → E1 A.gr = ⊤ → E1 A'.gr = ⊤ → IsCompatiblePrimitiveRootSystem₃ ε → δ.IsProfiniteNodalDatum → δ'.IsProfiniteNodalDatum → Real A C ε δ → Real A' C' ε δ' →
    ((∃ Θ : E ≃* E', IsContinuousIsoOver π π' Θ) ↔ ∃ u : ProfiniteInt₂ˣ, (scale₃ δ u).Iso ε δ')

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
