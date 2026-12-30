import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Statement

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def TreeWithCharacterActionAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), IsInertiaCyclotomicSurfaceExtension p π a b → HasNode π →
    ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), 0 < k ∧ G.Good p (nl π.ker) g ∧ G.Rig ∧ Nodes π (nl π.ker) G.c ∧
      ∀ e : E, ∃ (u : ℤ_[p]ˣ) (I : CuspidalGraphOfGroups.Iso G G), G.NatBy p G (MulAut.conjNormal e) u I ∧
        ActsOnSecondHomologyBy p a b (MulAut.conjNormal e) u

def TreeFunctorialityCommonUnitAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker))
    (Γ' : Subgroup (padicAbsGaloisGroup p)) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ') (g' : ℕ)
    (a' b' : Fin g' → (⊤ : Subgroup π'.ker)) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (G' : CuspidalGraphOfGroups π'.ker k' 0)
    (Θ : E ≃* E') (φ : π.ker ≃* π'.ker), IsInertiaCyclotomicSurfaceExtension p π a b → IsInertiaCyclotomicSurfaceExtension p π' a' b' →
    G.Good p (nl π.ker) g → Nodes π (nl π.ker) G.c → G'.Good p (nl π'.ker) g' → Nodes π' (nl π'.ker) G'.c →
    Continuous Θ → (∀ y : π.ker, (φ y : E') = Θ y) → ∃ (u : ℤ_[p]ˣ) (I : CuspidalGraphOfGroups.Iso G G'), G.NatBy p G' φ u I

def VertexStabilisersAreCurveGroupsAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (ε : ℕ → Qb p),
    IsCyclotomicSurfaceExtension p π a b → G.Good p (nl π.ker) g → Nodes π (nl π.ker) G.c → CurveSurfaceGroup.Eps p ε →
    IsOpen (E1 G : Set E) ∧ (E1 G).Normal ∧
      (∀ v : Fin (G.r + 1), (VertexStabiliser₂ G v).map π = (E1 G).map π ∧ VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
      ∃ (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), HasCurveVertexStabilisers C ε h

def NodalTheoremClosedAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (ε : ℕ → Qb p),
    IsCyclotomicSurfaceExtension p π a b → HasNode π → CurveSurfaceGroup.Eps p ε →
    ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), 0 < k ∧ G.Good p (nl π.ker) g ∧ G.Rig ∧ Nodes π (nl π.ker) G.c ∧
      (∀ e : E, ∃ I : CuspidalGraphOfGroups.Iso G G, G.NatBy p G (MulAut.conjNormal e) (chE π e) I) ∧
      IsOpen (E1 G : Set E) ∧ (E1 G).Normal ∧
      (∀ v : Fin (G.r + 1), (VertexStabiliser₂ G v).map π = (E1 G).map π ∧ VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
      ∃ (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), HasCurveVertexStabilisers C ε h

end

end AbsoluteGrothendieck.NodalSurfaceGroup
