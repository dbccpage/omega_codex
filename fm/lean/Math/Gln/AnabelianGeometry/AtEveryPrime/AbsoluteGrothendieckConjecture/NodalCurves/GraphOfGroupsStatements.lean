import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GraphOfGroupsStatements

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def GraphOfGroupsRigidityAtEveryPrime : Prop := 2 ≤ p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (k : ℕ) (G : CuspidalGraphOfGroups F k n), ProP p F → MarkSys p α β x →
    G.Str p x → G.Cls x → G.Conn p → G.Pres p → G.Rig

def GraphOfNodeFamilyExistsAtEveryPrime : Prop := PT_Cut p → EdgeClassIsoMapsStabilisers p → 2 ≤ p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (k : ℕ) (c : Fin k → F), ProP p F →
    MarkSys p α β x → (∀ e : Fin k, MaxCyc (c e) ∧ c e ∉ Cusp x) →
    (∀ e e' : Fin k, e ≠ e' → ¬ ConjCyc (c e) (c e')) → Adm p α β x c →
    ∃ G : CuspidalGraphOfGroups F k n, G.Str p x ∧ G.Conn p ∧ G.Cnt g ∧ ∀ e : Fin k, ConjCyc (c e) (G.c e)

def VertexGroupsMapIntoConjugateVertexGroupsAtEveryPrime : Prop := PT_Cut p → RN_Cut p → EdgeClassIsoMapsStabilisers p → 2 ≤ p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F)
    (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F'] (g' : ℕ) (α' β' : Fin g' → F') (x' : Fin n → F') (k k' : ℕ) (G : CuspidalGraphOfGroups F k n) (G' : CuspidalGraphOfGroups F' k' n)
    (φ : F ≃* F') (u : ℤ_[p]ˣ) (ε : Fin k ≃ Fin k'), ProP p F → MarkSys p α β x → MarkSys p α' β' x' →
    G.Good p x g → G'.Good p x' g' → Continuous φ → MkBy p x x' φ u →
    (∀ e : Fin k, ConjCyc (G'.c (ε e)) (φ (G.c e))) →
    ∀ v : Fin (G.r + 1), ∃ (w : Fin (G'.r + 1)) (f : F'), ∀ d ∈ G.D v, f⁻¹ * φ d * f ∈ G'.D w

def GraphOfGroupsFunctorialityAtEveryPrime : Prop := 2 ≤ p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F)
    (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F'] (g' : ℕ) (α' β' : Fin g' → F') (x' : Fin n → F') (k k' : ℕ) (G : CuspidalGraphOfGroups F k n) (G' : CuspidalGraphOfGroups F' k' n)
    (φ : F ≃* F') (u : ℤ_[p]ˣ), ProP p F → MarkSys p α β x → MarkSys p α' β' x' →
    G.Good p x g → G'.Good p x' g' → Continuous φ → MkBy p x x' φ u →
    (∀ e : Fin k, ∃ e' : Fin k', ConjCyc (G'.c e') (φ (G.c e))) →
    (∀ e' : Fin k', ∃ e : Fin k, ConjCyc (G'.c e') (φ (G.c e))) → ∃ I : CuspidalGraphOfGroups.Iso G G', Legs I ∧ G.NatBy p G' φ u I

def MarkedExtensionNodesExistAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), Hyp p π α β x →
    ∃ (k : ℕ) (c : Fin k → π.ker), (∀ e : Fin k, MaxCyc (c e) ∧ c e ∉ Cusp x) ∧
      (∀ e e' : Fin k, e ≠ e' → ¬ ConjCyc (c e) (c e')) ∧ Nodes π x c ∧ Adm p α β x c

end

end AbsoluteGrothendieck.MarkedGraphOfGroups
