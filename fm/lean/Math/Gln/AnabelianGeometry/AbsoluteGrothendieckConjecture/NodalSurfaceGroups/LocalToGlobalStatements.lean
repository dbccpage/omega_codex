import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.IntermediateStatements

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Inj_Cut : Prop := Stab_Cut p → Lim_Cut p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (Θ : E ≃* E),
    IsCyclotomicSurfaceExtension p π a b → G.Good p (nl π.ker) g → Nodes π (nl π.ker) G.c → Continuous Θ → (∀ e : E, π (Θ e) = π e) →
    (∀ v : Fin (G.r + 1), ∃ f : π.ker, ∀ γ ∈ VertexStabiliser₂ G v, Θ γ = f * γ * (f : E)⁻¹) →
    ∃ f : π.ker, ∀ e : E, Θ e = f * e * (f : E)⁻¹
def Ext_Cut : Prop := Stab_Cut p → Lim_Cut p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker))
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (a' b' : Fin g' → (⊤ : Subgroup π'.ker)) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (G' : CuspidalGraphOfGroups π'.ker k' 0)
    (I : CuspidalGraphOfGroups.Iso G G') (Θ : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' (I.σ v))
    (φ : ∀ v : Fin (G.r + 1), G.D v ≃* G'.D (I.σ v)) (s : Fin k → π'.ker) (u : ℤ_[p]ˣ),
    IsCyclotomicSurfaceExtension p π a b → IsCyclotomicSurfaceExtension p π' a' b' → G.Good p (nl π.ker) g → Nodes π (nl π.ker) G.c →
    G'.Good p (nl π'.ker) g' → Nodes π' (nl π'.ker) G'.c →
    E1 G = ⊤ → E1 G' = ⊤ → (∀ v : Fin (G.r + 1), Continuous (Θ v) ∧ Continuous (φ v) ∧
      (∀ γ : VertexStabiliser₂ G v, π' (Θ v γ) = π γ) ∧ (∀ d : G.D v, Θ v (inc G v d) = inc G' (I.σ v) (φ v d)) ∧
      ∀ (c : FlagAtVertex G v) (c' : FlagAtVertex G' (I.σ v)), c'.1 = I.τ c.1 →
        ∃ d : G'.D (I.σ v), IsPadicPower₄ p (yAt G' (I.σ v) c') u (d * φ v (yAt G v c) * d⁻¹)) →
    (∀ (e : Fin k) (γ : VertexStabiliser₂ G (G.vt e)) (η : VertexStabiliser₂ G (G.vo e)), (γ : E) ∈ St G (Sum.inl (e, true)) →
      (η : E) = (G.t e : E)⁻¹ * γ * G.t e → (Θ _ γ : E') = s e * Θ _ η * (s e : E')⁻¹) →
    ∃ (Ψ : E ≃* E') (q : Fin (G.r + 1) → π'.ker), IsContinuousIsoOver π π' Ψ ∧
      ∀ (v : Fin (G.r + 1)) (γ : VertexStabiliser₂ G v), Ψ γ = q v * Θ v γ * (q v : E')⁻¹
def StabiliserIsomorphismsGlue : Prop := Stab_Cut p → Lim_Cut p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker))
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (a' b' : Fin g' → (⊤ : Subgroup π'.ker)) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (G' : CuspidalGraphOfGroups π'.ker k' 0)
    (I : CuspidalGraphOfGroups.Iso G G') (Θ : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' (I.σ v))
    (φ : ∀ v : Fin (G.r + 1), G.D v ≃* G'.D (I.σ v)) (s : Fin k → π'.ker) (u : ℤ_[p]ˣ),
    IsCyclotomicSurfaceExtension p π a b → IsCyclotomicSurfaceExtension p π' a' b' → G.Good p (nl π.ker) g → Nodes π (nl π.ker) G.c →
    G'.Good p (nl π'.ker) g' → Nodes π' (nl π'.ker) G'.c →
    (∀ v : Fin (G.r + 1), Continuous (Θ v) ∧ Continuous (φ v) ∧
      (∀ γ : VertexStabiliser₂ G v, π' (Θ v γ) = π γ) ∧ (∀ d : G.D v, Θ v (inc G v d) = inc G' (I.σ v) (φ v d)) ∧
      ∀ (c : FlagAtVertex G v) (c' : FlagAtVertex G' (I.σ v)), c'.1 = I.τ c.1 →
        ∃ d : G'.D (I.σ v), IsPadicPower₄ p (yAt G' (I.σ v) c') u (d * φ v (yAt G v c) * d⁻¹)) →
    (∀ (e : Fin k) (γ : VertexStabiliser₂ G (G.vt e)) (η : VertexStabiliser₂ G (G.vo e)), (γ : E) ∈ St G (Sum.inl (e, true)) →
      (η : E) = (G.t e : E)⁻¹ * γ * G.t e → (Θ _ γ : E') = s e * Θ _ η * (s e : E')⁻¹) →
    ∃ (Ψ : E1 G ≃* E1 G') (q : Fin (G.r + 1) → π'.ker), Continuous Ψ ∧ (∀ e : E1 G, π' (Ψ e) = π e) ∧
      ∀ (v : Fin (G.r + 1)) (γ : VertexStabiliser₂ G v) (e : E1 G), (e : E) = γ → (Ψ e : E') = q v * Θ v γ * (q v : E')⁻¹

end
end AbsoluteGrothendieck.NodalSurfaceGroup
