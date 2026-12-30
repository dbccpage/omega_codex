import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Statement

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SemilinearTowerGluing : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker))
    (Γ' : Subgroup (padicAbsGaloisGroup p)) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ') (g' : ℕ)
    (a' b' : Fin g' → (⊤ : Subgroup π'.ker)) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (G' : CuspidalGraphOfGroups π'.ker k' 0)
    (ε : ℕ → Qb p) (C : Cvs G) (C' : Cvs G') (h : Fin (G.r + 1) → ℤ_[p]ˣ) (h' : Fin (G'.r + 1) → ℤ_[p]ˣ)
    (σ : padicAbsGaloisGroup p) (Θ : E ≃* E') (φ : π.ker ≃* π'.ker),
    IsCyclotomicSurfaceExtension p π a b → IsCyclotomicSurfaceExtension p π' a' b' → G.Good p (nl π.ker) g → Nodes π (nl π.ker) G.c →
    G'.Good p (nl π'.ker) g' → Nodes π' (nl π'.ker) G'.c → CurveSurfaceGroup.Eps p ε → HasCurveVertexStabilisers C ε h → HasCurveVertexStabilisers C' ε h' →
    Continuous Θ → (∀ y : π.ker, (φ y : E') = Θ y) → (∀ e : E, (π' (Θ e) : padicAbsGaloisGroup p) = σ * π e * σ⁻¹) →
    ∃ (u : ℤ_[p]ˣ) (I : CuspidalGraphOfGroups.Iso G G'), G.NatBy p G' φ u I ∧ ∀ v : Fin (G.r + 1),
      (h v : ℤ_[p]) * u = h' (I.σ v) * chG p σ ∧ ∃ (f : π'.ker) (T : Fx (C v).π ≃+* Fx (C' (I.σ v)).π),
        (∀ γ : E, γ ∈ VertexStabiliser₂ G v ↔ (f : E')⁻¹ * Θ γ * f ∈ VertexStabiliser₂ G' (I.σ v)) ∧ (C v).SemiT (C' (I.σ v)) σ T ∧
        ∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G' (I.σ v)), (γ' : E') = (f : E')⁻¹ * Θ γ * f → (C v).ConjugatesAction (C' (I.σ v)) T γ γ'

end
end AbsoluteGrothendieck.NodalSurfaceGroup
