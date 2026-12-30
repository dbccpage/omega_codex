import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.FunctorialityStatements

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def InducedGraphBijectionAtEveryPrime : Prop := 2 ≤ p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F)
    (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F'] (g' : ℕ) (α' β' : Fin g' → F') (x' : Fin n → F') (k k' : ℕ) (G : CuspidalGraphOfGroups F k n) (G' : CuspidalGraphOfGroups F' k' n)
    (φ : F ≃* F') (u : ℤ_[p]ˣ), ProP p F → MarkSys p α β x → MarkSys p α' β' x' →
    G.Good p x g → G'.Good p x' g' → G.Rig → G'.Rig → Continuous φ → MkBy p x x' φ u →
    (∀ e : Fin k, ∃ e' : Fin k', ConjCyc (G'.c e') (φ (G.c e))) →
    (∀ e' : Fin k', ∃ e : Fin k, ConjCyc (G'.c e') (φ (G.c e))) →
    (∀ v : Fin (G.r + 1), ∃ (w : Fin (G'.r + 1)) (f : F'), ∀ d ∈ G.D v, f⁻¹ * φ d * f ∈ G'.D w) →
    (∀ w : Fin (G'.r + 1), ∃ (v : Fin (G.r + 1)) (f : F), ∀ d ∈ G'.D w, f⁻¹ * φ.symm d * f ∈ G.D v) →
    ∃ I : CuspidalGraphOfGroups.Iso G G', Legs I ∧ MapsVertexAndFlagGroups G G' φ I

def InducedFlagExponentAtEveryPrime : Prop := 2 ≤ p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F)
    (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F'] (g' : ℕ) (α' β' : Fin g' → F') (x' : Fin n → F') (k k' : ℕ) (G : CuspidalGraphOfGroups F k n) (G' : CuspidalGraphOfGroups F' k' n)
    (φ : F ≃* F') (u : ℤ_[p]ˣ) (I : CuspidalGraphOfGroups.Iso G G'), ProP p F → MarkSys p α β x → MarkSys p α' β' x' →
    G.Good p x g → G'.Good p x' g' → Continuous φ → MkBy p x x' φ u → Legs I → MapsVertexAndFlagGroups G G' φ I → G.NatBy p G' φ u I

end

end AbsoluteGrothendieck.MarkedGraphOfGroups
