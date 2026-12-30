import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.ChainStatements

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsOpenNormalInExtension PreAll MkAll Quo HypW)
open AbsoluteGrothendieck.LevelTreeComparison (Op cj LevelVertices LevelEdges)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def Can (π : E →* Γ) {k n : ℕ} (x : Fin n → π.ker) (G : CuspidalGraphOfGroups π.ker k n) : Prop := ∀ N : Subgroup π.ker, IsOpenNormalInExtension p π N →
  (∀ W : Subgroup π.ker, W ∈ LevelVertices π x N ↔ ∃ (v : Fin (G.r + 1)) (f : π.ker), W = (cj f (G.D v) ⊓ N) ⊔ Op p N) ∧
  ∀ C : Subgroup π.ker, C ∈ LevelEdges π x N ↔ ∃ (e : Fin k) (f : π.ker), C = (cj f (Cyc (G.c e)) ⊓ N) ⊔ Op p N
def WeightAndNoNodeAtSmallLevels (π : E →* Γ) {n : ℕ} (x : Fin n → π.ker) : Prop :=
  ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ U ≤ N, IsOpenNormalInExtension p π U ∧ HypW p π x U
def WeightConditionAtOpenSubgroup (π : E →* Γ) (U : Subgroup π.ker) : Prop :=
  ∃ (EU : Subgroup E) (Γ1 : Subgroup (padicAbsGaloisGroup p)) (E1 : Type) (_ : Group E1) (_ : TopologicalSpace E1)
    (_ : IsTopologicalGroup E1) (_ : CompactSpace E1) (_ : T2Space E1) (_ : TotallyDisconnectedSpace E1)
    (π1 : E1 →* Γ1) (Q : EU →* E1) (q : U →* π1.ker), Quo p π U EU π1 Q q ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π1
end

def NodalTheoremWithLevels : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), MarkedSurfaceExtensionHypotheses p π α β x →
    ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n), Nod p π x g G ∧ Can p π x G ∧ (k = 0 ↔ WeightAndNoNodeAtSmallLevels p π x)
def EdgelessGraphOfGroupsCase : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (G : CuspidalGraphOfGroups π.ker 0 n), MarkedSurfaceExtensionHypotheses p π α β x → Nod p π x g G →
    ProfiniteSurfaceGroupLocal.IsQuotE p π.ker.subtype π x g True ∧ WeightAndNoNodeAtSmallLevels p π x
def NoNodeLevelHasNoEdge : Prop := LevelTreeComparison.LevelTrees p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (U : Subgroup π.ker), MarkedSurfaceExtensionHypotheses p π α β x → IsOpenNormalInExtension p π U → HypW p π x U →
    LevelEdges π x U = ∅
def CofinalityStatement : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ), Continuous π →
    (∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ U ≤ N, IsOpenNormalInExtension p π U ∧ WeightConditionAtOpenSubgroup p π U) → CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π
def ExistsCompleteCurveInstance : Prop := p ≠ 2 → ∀ g n : ℕ, 1 ≤ n → 3 ≤ 2 * g + n →
    ∃ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E)
      (_ : CompactSpace E) (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (α β : Fin g → π.ker)
      (x : Fin n → π.ker), MarkedSurfaceExtensionHypotheses p π α β x

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem
