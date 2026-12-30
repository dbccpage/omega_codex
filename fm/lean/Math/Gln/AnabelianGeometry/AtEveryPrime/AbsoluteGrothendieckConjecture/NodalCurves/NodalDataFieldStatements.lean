import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodalDataFieldStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.OneCuspStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Statement

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure InAtEveryPrime : Prop where
  top : CrossedProductExtension.NonsplitLocalTheoremAtLeastOneCuspAtEveryPrime p
  isom : ProPCurveIsomorphisms.GroupIsoFromFieldIsoPosCuspsAtEveryPrime p
  plc : ProPCurveIsomorphisms.Plc_Cut p
  fn : ProPCurveIsomorphisms.Fun_Cut p
  pow : CurveSurfaceGroup.Pow_Cut p
  grp : CurveSurfaceGroup.CurveGroupExists p
  mk' : CurveSurfaceGroup.Mk_Cut p
  sec : CurveSurfaceGroup.Sec_Cut p
  rho : CurveSurfaceGroup.Rho_Cut p

def VertexAndFlagStabilisersAtEveryPrime₂ : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n),
    Hyp p π α β x → G.Good p x g → Nodes π x G.c → G.Rig ∧
    (∀ e : E, ∃ I : CuspidalGraphOfGroups.Iso G G, Legs I ∧ G.NatBy p G (MulAut.conjNormal e) (chE π e) I ∧
      (e ∈ E1 G ↔ I.τ = Equiv.refl _)) ∧
    IsOpen (E1 G : Set E) ∧ (E1 G).Normal ∧ π.ker ≤ E1 G ∧
    (∀ v : Fin (G.r + 1), IsClosed (VertexStabiliser₂ G v : Set E) ∧ (VertexStabiliser₂ G v).map π = (E1 G).map π ∧
      VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
    (∀ b : GraphFlag k n, IsClosed (St G b : Set E) ∧ St G b ≤ VertexStabiliser₂ G (G.vx b) ∧ (St G b).map π = (E1 G).map π ∧
      St G b ⊓ π.ker = (Cyc (G.y b)).map π.ker.subtype ∧ MaxCyc (G.y b) ∧
      (∀ γ ∈ St G b, IsPadicPower₄ p (G.y b) (chE π γ) (MulAut.conjNormal γ (G.y b))) ∧
      ∀ γ ∈ VertexStabiliser₂ G (G.vx b), ∃ d ∈ G.D (G.vx b), ((d : π.ker) : E)⁻¹ * γ ∈ St G b) ∧
    ∀ (b1 b2 : GraphFlag k n) (t : π.ker), Edge G b1 b2 t → t * G.y b2 * t⁻¹ * G.y b1 = 1 ∧
      ∀ γ : E, γ ∈ St G b1 ↔ (t : E)⁻¹ * γ * t ∈ St G b2

def VertexCurvesExistAtEveryPrime : Prop := InAtEveryPrime p → VertexAndFlagStabilisersAtEveryPrime₂ p → 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (ε : ℕ → Qb p),
    Hyp p π α β x → G.Good p x g → Nodes π x G.c → CurveSurfaceGroup.Eps p ε →
    ∃ (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), HasCurveVertexStabilisers C ε h

end

end AbsoluteGrothendieck.MarkedGraphOfGroups
