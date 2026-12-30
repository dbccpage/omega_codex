import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Statement

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ExistsCompleteCurveInstance : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k n : ℕ) (S : NodalGraphShape k n) (h : Fin (S.r + 1) → ℤ_[p]ˣ)
    (θ : Fin k → Γ → ℤ_[p]), (∀ v : Fin (S.r + 1), S.gv v = 0) → (∀ e : Fin k, Coc (θ e)) →
    ∃ δ : Dat p Γ S, δ.IsFieldNodalDatum ∧ δ.h = h ∧ δ.θ = θ
def NodalInstance : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (g n : ℕ), IsOpen (Γ : Set (padicAbsGaloisGroup p)) →
    (g = 1 ∧ n = 1 ∨ g = 0 ∧ n = 4) →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (α β : Fin g → π.ker) (x : Fin n → π.ker),
      Hyp p π α β x ∧ ¬ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x

end
end AbsoluteGrothendieck.NodalDataConverse
