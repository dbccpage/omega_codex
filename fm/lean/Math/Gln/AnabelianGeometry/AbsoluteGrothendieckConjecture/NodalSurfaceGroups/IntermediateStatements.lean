import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Statement

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def JumpMapSurjective {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n : ℕ} (G : CuspidalGraphOfGroups F k n) : Prop :=
  ∀ h : Fin k → F → ZMod p, (∀ e : Fin k, IsLocallyConstant (h e)) →
    (∀ (e : Fin k) (f : F), ∀ d ∈ Cyc (G.c e), h e (f * d) = h e f) →
    ∃ A : Fin (G.r + 1) → F → ZMod p, (∀ v : Fin (G.r + 1), IsLocallyConstant (A v)) ∧
      (∀ (v : Fin (G.r + 1)) (f : F), ∀ d ∈ G.D v, A v (f * d) = A v f) ∧
      ∀ (e : Fin k) (f : F), A (G.vt e) f - A (G.vo e) (f * G.t e) = h e f

def Mal_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), ProP p F → SurfSys p ⊤ g a b →
    (∀ d : F, d ≠ 1 → ∃ c : F, MaxCyc c ∧ d ∈ Cyc c) ∧
      (∀ c s d : F, MaxCyc c → d ≠ 1 → d ∈ Cyc c → s * d * s⁻¹ ∈ Cyc c → s ∈ Cyc c) ∧
      (∀ c : F, ∃ e : Multiplicative ℤ_[p] →* F, Continuous e ∧ e (Multiplicative.ofAdd 1) = c ∧
        e.range = Cyc c ∧ (c ≠ 1 → Function.Injective e)) ∧
      ∀ c : F, (∀ s : F, s * c = c * s) → c = 1
def Nodes_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), IsInertiaCyclotomicSurfaceExtension p π a b →
    ∃ (k : ℕ) (c : Fin k → π.ker), orthogonalProcyclicHypotheses p g a b c ∧ Nodes π (nl π.ker) c
def Pre_Cut : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F), orthogonalProcyclicHypotheses p g a b c → 0 < k →
    ∃ G : CuspidalGraphOfGroups F k 0, G.Str p (nl F) ∧ G.Conn p ∧ G.Cnt g ∧ JumpMapSurjective p G ∧ ∀ e : Fin k, ConjCyc (c e) (G.c e)
def Pres_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k : ℕ) (G : CuspidalGraphOfGroups F k 0), ProP p F → G.Str p (nl F) → G.Conn p → JumpMapSurjective p G →
    G.Pres p
def Mark_Cut : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (G : CuspidalGraphOfGroups F k 0), ProP p F → SurfSys p ⊤ g a b →
    G.Str p (nl F) → G.Conn p → G.Cnt g → G.Pres p →
    ∃ G' : CuspidalGraphOfGroups F k 0, G'.Str p (nl F) ∧ G'.Conn p ∧ G'.Cnt g ∧ G'.Pres p ∧ G'.IsMarkedGraph p (nl F) ∧
      ∀ e : Fin k, Cyc (G'.c e) = Cyc (G.c e)
def Link_Cut : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (G : CuspidalGraphOfGroups F k 0) (φ : F ≃* F) (u : ℤ_[p]) (I : CuspidalGraphOfGroups.Iso G G),
    ProP p F → SurfSys p ⊤ g a b → G.Good p (nl F) g → Continuous φ → G.NatBy p G φ u I → ActsOnSecondHomologyBy p a b φ u
def Rig_Cut : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (G : CuspidalGraphOfGroups F k 0), ProP p F → SurfSys p ⊤ g a b →
    G.Str p (nl F) → G.Cls (nl F) → G.Conn p → G.Pres p → G.Rig
def ClosedSurfaceGroupFunctoriality : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F))
    (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F'] (g' : ℕ) (a' b' : Fin g' → (⊤ : Subgroup F')) (k k' : ℕ) (G : CuspidalGraphOfGroups F k 0) (G' : CuspidalGraphOfGroups F' k' 0) (φ : F ≃* F'), ProP p F → SurfSys p ⊤ g a b →
    SurfSys p ⊤ g' a' b' → G.Good p (nl F) g → G'.Good p (nl F') g' → Continuous φ →
    (∀ e : Fin k, ∃ e' : Fin k', ConjCyc (G'.c e') (φ (G.c e))) →
    (∀ e' : Fin k', ∃ e : Fin k, ConjCyc (G'.c e') (φ (G.c e))) →
    ∃ (u : ℤ_[p]ˣ) (I : CuspidalGraphOfGroups.Iso G G'), G.NatBy p G' φ u I
def Stab_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0),
    IsCyclotomicSurfaceExtension p π a b → G.Good p (nl π.ker) g → Nodes π (nl π.ker) G.c → G.Rig ∧
    (∀ e : E, ∃ I : CuspidalGraphOfGroups.Iso G G, Legs I ∧ G.NatBy p G (MulAut.conjNormal e) (chE π e) I ∧
      (e ∈ E1 G ↔ I.τ = Equiv.refl _)) ∧
    IsOpen (E1 G : Set E) ∧ (E1 G).Normal ∧ π.ker ≤ E1 G ∧
    (∀ v : Fin (G.r + 1), IsClosed (VertexStabiliser₂ G v : Set E) ∧ (VertexStabiliser₂ G v).map π = (E1 G).map π ∧
      VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
    (∀ c : GraphFlag k 0, IsClosed (St G c : Set E) ∧ St G c ≤ VertexStabiliser₂ G (G.vx c) ∧ (St G c).map π = (E1 G).map π ∧
      St G c ⊓ π.ker = (Cyc (G.y c)).map π.ker.subtype ∧ MaxCyc (G.y c) ∧
      (∀ γ ∈ St G c, IsPadicPower₄ p (G.y c) (chE π γ) (MulAut.conjNormal γ (G.y c))) ∧
      ∀ γ ∈ VertexStabiliser₂ G (G.vx c), ∃ d ∈ G.D (G.vx c), ((d : π.ker) : E)⁻¹ * γ ∈ St G c) ∧
    ∀ (b1 b2 : GraphFlag k 0) (t : π.ker), Edge G b1 b2 t → t * G.y b2 * t⁻¹ * G.y b1 = 1 ∧
      ∀ γ : E, γ ∈ St G b1 ↔ (t : E)⁻¹ * γ * t ∈ St G b2
def Crv_Cut : Prop := Mal_Cut p → Stab_Cut p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (ε : ℕ → Qb p),
    IsCyclotomicSurfaceExtension p π a b → G.Good p (nl π.ker) g → Nodes π (nl π.ker) G.c → CurveSurfaceGroup.Eps p ε →
    ∃ (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), HasCurveVertexStabilisers C ε h

end
end AbsoluteGrothendieck.NodalSurfaceGroup
