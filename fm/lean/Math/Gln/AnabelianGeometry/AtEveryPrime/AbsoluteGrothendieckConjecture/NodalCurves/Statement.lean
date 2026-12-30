import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Statement

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def MarkedTreeActionAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), Hyp p π α β x →
    ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n), G.Good p x g ∧ G.Rig ∧ Nodes π x G.c ∧
      ∀ e : E, ∃ I : CuspidalGraphOfGroups.Iso G G, Legs I ∧ G.NatBy p G (MulAut.conjNormal e) (chE π e) I

def TreeFunctorialityAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker)
    (Γ' : Subgroup (padicAbsGaloisGroup p)) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ') (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (G' : CuspidalGraphOfGroups π'.ker k' n)
    (Θ : E ≃* E') (φ : π.ker ≃* π'.ker) (u : ℤ_[p]ˣ), Hyp p π α β x → Hyp p π' α' β' x' →
    G.Good p x g → Nodes π x G.c → G'.Good p x' g' → Nodes π' x' G'.c → Continuous Θ →
    (∀ y : π.ker, (φ y : E') = Θ y) → MkBy p x x' φ u → ∃ I : CuspidalGraphOfGroups.Iso G G', Legs I ∧ G.NatBy p G' φ u I

def GraphVertexPropertiesAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (ε : ℕ → Qb p),
    Hyp p π α β x → G.Good p x g → Nodes π x G.c → CurveSurfaceGroup.Eps p ε →
    IsOpen (E1 G : Set E) ∧ (E1 G).Normal ∧
      (∀ v : Fin (G.r + 1), (VertexStabiliser₂ G v).map π = (E1 G).map π ∧ VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
      (∃ (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), HasCurveVertexStabilisers C ε h) ∧ (g = 0 → E1 G = ⊤) ∧ (ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x ↔ k = 0)

def NodalStatementAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (ε : ℕ → Qb p),
    Hyp p π α β x → CurveSurfaceGroup.Eps p ε → ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n), G.Good p x g ∧ G.Rig ∧ Nodes π x G.c ∧
      IsOpen (E1 G : Set E) ∧ (E1 G).Normal ∧
      (∀ v : Fin (G.r + 1), (VertexStabiliser₂ G v).map π = (E1 G).map π ∧ VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
      (∃ (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), HasCurveVertexStabilisers C ε h) ∧ (g = 0 → E1 G = ⊤) ∧ (ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x ↔ k = 0)

end

end AbsoluteGrothendieck.MarkedGraphOfGroups
