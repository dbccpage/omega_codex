import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

def NodalLocalLaw (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (a b : Fin g → (⊤ : Subgroup π.ker))
    (ε : ℕ → PadicAlgCl p), NodalSurfaceGroup.IsCyclotomicSurfaceExtension p π a b → NodalSurfaceGroup.HasNode π → CurveSurfaceGroup.Eps p ε →
    ∃ (k : ℕ) (G : MarkedGraphOfGroups.CuspidalGraphOfGroups π.ker k 0), 0 < k ∧ G.Good p (NodalSurfaceGroup.nl π.ker) g ∧ G.Rig ∧ IsOpen (MarkedGraphOfGroups.E1 G : Set E) ∧
      (∀ v, (MarkedGraphOfGroups.VertexStabiliser₂ G v).map π = (MarkedGraphOfGroups.E1 G).map π ∧ MarkedGraphOfGroups.VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
      ∃ (C : MarkedGraphOfGroups.Cvs G) (u : Fin (G.r + 1) → ℤ_[p]ˣ), MarkedGraphOfGroups.HasCurveVertexStabilisers C ε u

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
