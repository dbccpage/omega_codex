import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodalDataFieldStatements

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Inj_Cut : Prop := Stab_Cut p → Lim_Cut p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (Θ : E ≃* E),
    Hyp p π α β x → G.Good p x g → Nodes π x G.c → Continuous Θ → (∀ e : E, π (Θ e) = π e) →
    (∀ v : Fin (G.r + 1), ∃ f : π.ker, ∀ γ ∈ VertexStabiliser₂ G v, Θ γ = f * γ * (f : E)⁻¹) →
    ∃ f : π.ker, ∀ e : E, Θ e = f * e * (f : E)⁻¹
def Ext_Cut : Prop := Stab_Cut p → Lim_Cut p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker)
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (G' : CuspidalGraphOfGroups π'.ker k' n)
    (I : CuspidalGraphOfGroups.Iso G G') (Θ : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' (I.σ v))
    (φ : ∀ v : Fin (G.r + 1), G.D v ≃* G'.D (I.σ v)) (s : Fin k → π'.ker),
    Hyp p π α β x → Hyp p π' α' β' x' → G.Good p x g → Nodes π x G.c → G'.Good p x' g' → Nodes π' x' G'.c →
    E1 G = ⊤ → E1 G' = ⊤ → Legs I → (∀ v : Fin (G.r + 1), Continuous (Θ v) ∧ Continuous (φ v) ∧
      (∀ γ : VertexStabiliser₂ G v, π' (Θ v γ) = π γ) ∧ (∀ d : G.D v, Θ v (inc G v d) = inc G' (I.σ v) (φ v d)) ∧
      ∀ (b : FlagAtVertex G v) (b' : FlagAtVertex G' (I.σ v)), b'.1 = I.τ b.1 → IsConj (φ v (yAt G v b)) (yAt G' (I.σ v) b')) →
    (∀ (e : Fin k) (γ : VertexStabiliser₂ G (G.vt e)) (η : VertexStabiliser₂ G (G.vo e)), (γ : E) ∈ St G (Sum.inl (e, true)) →
      (η : E) = (G.t e : E)⁻¹ * γ * G.t e → (Θ _ γ : E') = s e * Θ _ η * (s e : E')⁻¹) →
    ∃ (Ψ : E ≃* E') (q : Fin (G.r + 1) → π'.ker), MkIso π π' x x' Ψ ∧
      ∀ (v : Fin (G.r + 1)) (γ : VertexStabiliser₂ G v), Ψ γ = q v * Θ v γ * (q v : E')⁻¹

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
