import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Statement

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def NodalTheoremCircleSection : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (ε : ℕ → Qb p),
    IsInertiaCyclotomicSurfaceExtension p π a b → Circ π → CurveSurfaceGroup.Eps p ε →
    ∃ (Γ0 : Subgroup (padicAbsGaloisGroup p)) (k : ℕ) (G : CuspidalGraphOfGroups (res π Γ0).ker k 0), Γ0 ≤ Γ ∧ IsOpen (Γ0 : Set (padicAbsGaloisGroup p)) ∧
      (Γ0.subgroupOf Γ).Normal ∧ 0 < k ∧ G.Good p (nl (res π Γ0).ker) g ∧ G.Rig ∧
      Nodes (res π Γ0) (nl (res π Γ0).ker) G.c ∧
      (∀ e : Over π Γ0, ∃ I : CuspidalGraphOfGroups.Iso G G, G.NatBy p G (MulAut.conjNormal e) (chE (res π Γ0) e) I) ∧
      IsOpen (E1 G : Set (Over π Γ0)) ∧ (E1 G).Normal ∧
      (∀ v : Fin (G.r + 1), (VertexStabiliser₂ G v).map (res π Γ0) = (E1 G).map (res π Γ0) ∧
        VertexStabiliser₂ G v ⊓ (res π Γ0).ker = (G.D v).map (res π Γ0).ker.subtype) ∧
      ∃ (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), HasCurveVertexStabilisers C ε h
def ActionOnNodalDatum : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (ε : ℕ → Qb p)
    (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), IsCyclotomicSurfaceExtension p π a b → G.Good p (nl π.ker) g → Nodes π (nl π.ker) G.c →
    CurveSurfaceGroup.Eps p ε → HasCurveVertexStabilisers C ε h → ∀ s : Γ, ∃ (I : CuspidalGraphOfGroups.Iso G G) (A : ∀ v : Fin (G.r + 1), (C v).M ≃+* (C (I.σ v)).M),
      (∀ v : Fin (G.r + 1), h (I.σ v) = h v ∧ (∃ e : E, π e = s ∧ CarriesVertexGroupInducing C e v (I.σ v) (A v)) ∧
        (∀ (e : E) (w : Fin (G.r + 1)) (B : (C v).M ≃+* (C w).M), π e = s → CarriesVertexGroupInducing C e v w B → w = I.σ v ∧ HEq B (A v)) ∧
        ∀ (b : FlagAtVertex G v) (b' : FlagAtVertex G (I.σ v)), b'.1 = I.τ b.1 → ∀ z : (C v).M,
          z ∈ ((C v).b b).1 ↔ A v z ∈ ((C (I.σ v)).b b').1) ∧
      ∀ (v w : Fin (G.r + 1)) (b1 : FlagAtVertex G v) (b2 : FlagAtVertex G w) (t : π.ker) (b1' : FlagAtVertex G (I.σ v))
        (b2' : FlagAtVertex G (I.σ w)) (t' : π.ker) (s1 : (C v).M) (s2 : (C w).M) (θ θ' : E → ℤ_[p]),
        Edge G b1.1 b2.1 t → Edge G b1'.1 b2'.1 t' → b1'.1 = I.τ b1.1 → (C v).Par b1 s1 → (C w).Par b2 s2 →
        IsThicknessCharacter C ε h b1 b2 t s1 s2 θ → IsThicknessCharacter C ε h b1' b2' t' (A v s1) (A w s2) θ' →
        ∃ m : ℤ_[p], ∀ γ ∈ St G b1.1, ∀ γ' ∈ St G b1'.1, π γ' = s * π γ * s⁻¹ →
          θ' γ' - chG p s * θ γ = (chE π γ - 1) * m
def NodalIsomorphismsClosed : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker))
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (a' b' : Fin g' → (⊤ : Subgroup π'.ker)) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (G' : CuspidalGraphOfGroups π'.ker k' 0)
    (ε : ℕ → Qb p) (C : Cvs G) (C' : Cvs G') (h : Fin (G.r + 1) → ℤ_[p]ˣ) (h' : Fin (G'.r + 1) → ℤ_[p]ˣ),
    IsCyclotomicSurfaceExtension p π a b → IsCyclotomicSurfaceExtension p π' a' b' → G.Good p (nl π.ker) g → Nodes π (nl π.ker) G.c →
    G'.Good p (nl π'.ker) g' → Nodes π' (nl π'.ker) G'.c → CurveSurfaceGroup.Eps p ε → HasCurveVertexStabilisers C ε h → HasCurveVertexStabilisers C' ε h' →
    (∀ Θ : E ≃* E', IsContinuousIsoOver π π' Θ → ∃! x : GraphFieldBijection C C' × ℤ_[p]ˣ,
      x.1.IsNodalDataIso ε (fun v : Fin (G.r + 1) => x.2 * h v) h' ∧ x.1.Eqv ∧ x.1.Ind Θ) ∧
    ∀ (δ : GraphFieldBijection C C') (u : ℤ_[p]ˣ), δ.IsNodalDataIso ε (fun v : Fin (G.r + 1) => u * h v) h' → δ.Eqv →
      ∃ Θ : E ≃* E', IsContinuousIsoOver π π' Θ ∧ δ.Ind Θ ∧
        ∀ Θ1 : E ≃* E', IsContinuousIsoOver π π' Θ1 → (δ.Ind Θ1 ↔ ∃ f : π'.ker, ∀ e : E, Θ1 e = f * Θ e * (f : E')⁻¹)

end
end AbsoluteGrothendieck.NodalSurfaceGroup
