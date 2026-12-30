import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.LevelLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Statement

namespace AbsoluteGrothendieck.VertexKernelTriviality
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂)
noncomputable section

structure SubgroupTreeData (F : Type) [Group F] where
  VertexSubgroups : Subgroup F → Set (Subgroup F)
  Ed : Subgroup F → Set (Subgroup F)
  dg : Subgroup F → Subgroup F → ℕ

variable (p : ℕ) [Fact p.Prime]
section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (T : SubgroupTreeData F)
def CuspGroupAtLevel (N : Subgroup F) (z f : F) : Subgroup F := (Cyc (f * z * f⁻¹) ⊓ N) ⊔ LevelTreeComparison.Op p N
def SubgroupTreeData.AreEndsOfEdge (N C V1 V2 : Subgroup F) : Prop :=
  C ∈ T.Ed N ∧ V1 ∈ T.VertexSubgroups N ∧ V2 ∈ T.VertexSubgroups N ∧ V1 ≠ V2 ∧ C ≤ V1 ∧ C ≤ V2
def MovesTripleAs (N1 : Subgroup F) (h : F) (C U U' : Subgroup F) : Prop :=
  ∃ u ∈ N1, cj h C = cj u C ∧ cj h U = cj u U ∧ cj h U' = cj u U'
def SubgroupTreeData.Path (N2 N1 : Subgroup F) (A : F → Prop) : Subgroup F → Subgroup F → Prop := Relation.ReflTransGen
  fun U U' : Subgroup F => ∃ C : Subgroup F, T.AreEndsOfEdge N2 C U U' ∧ ∀ h : F, A h → MovesTripleAs N1 h C U U'
structure SubgroupTreeData.Ax1 {n : ℕ} (x : Fin n → F) (g : ℕ) (N : Subgroup F) : Prop where
  eqV : ∀ h ∈ SubgroupNormaliser N, ∀ V ∈ T.VertexSubgroups N, cj h V ∈ T.VertexSubgroups N
  eqE : ∀ h ∈ SubgroupNormaliser N, ∀ C ∈ T.Ed N, cj h C ∈ T.Ed N
  eqD : ∀ u ∈ N, ∀ V ∈ T.VertexSubgroups N, T.dg N (cj u V) = T.dg N V
  sub : ∀ X ∈ T.VertexSubgroups N ∪ T.Ed N, LevelTreeComparison.Op p N < X ∧ X ≤ N ∧ N ⊓ SubgroupNormaliser X = X
  two : ∀ C V1 V2 : Subgroup F, T.AreEndsOfEdge N C V1 V2 → ∀ W ∈ T.VertexSubgroups N, C ≤ W → W = V1 ∨ W = V2
  leg : ∀ (j : Fin n) (f : F), ∃! V : Subgroup F, V ∈ T.VertexSubgroups N ∧ CuspGroupAtLevel p N (x j) f ≤ V
  legK : ∀ (j : Fin n) (f : F), ∀ V ∈ T.VertexSubgroups N, CuspGroupAtLevel p N (x j) f ≤ V → ∀ k : F, CentralisesModProPResidual p N V k →
    ∃ u ∈ N, InC (x j) f (u * k)
  conn : ∀ b : Subgroup F → Prop, (∀ V ∈ T.VertexSubgroups N, ∀ u ∈ N, b V → b (cj u V)) →
    (∀ C V1 V2 : Subgroup F, T.AreEndsOfEdge N C V1 V2 → b V1 → b V2) → ∀ V1 ∈ T.VertexSubgroups N, ∀ V2 ∈ T.VertexSubgroups N, b V1 → b V2
  finE : ∃ S : Set (Subgroup F × Subgroup F × Subgroup F), S.Finite ∧ ∀ C V1 V2 : Subgroup F, T.AreEndsOfEdge N C V1 V2 →
    ∃ t ∈ S, T.AreEndsOfEdge N t.1 t.2.1 t.2.2 ∧ ∃ u ∈ N, C = cj u t.1 ∧ V1 = cj u t.2.1 ∧ V2 = cj u t.2.2
  finV : ∃ (r : ℕ) (V : Fin r → Subgroup F), (∀ i : Fin r, V i ∈ T.VertexSubgroups N) ∧
    (∀ W ∈ T.VertexSubgroups N, ∃! i : Fin r, ∃ u ∈ N, W = cj u (V i)) ∧ ∑ i : Fin r, T.dg N (V i) = N.index * (2 * g + n - 2)
  pos : ∀ V ∈ T.VertexSubgroups N, 0 < T.dg N V
  kp : ∀ V ∈ T.VertexSubgroups N, ∀ s : F, CentralisesModProPResidual p N V s → ∃ m : ℕ, Nat.Coprime p m ∧ s ^ m ∈ N
  kN : ∀ V ∈ T.VertexSubgroups N, ∀ s ∈ N, CentralisesModProPResidual p N V s → s ∈ LevelTreeComparison.Op p N
  kcm : ∀ C V1 V2 : Subgroup F, T.AreEndsOfEdge N C V1 V2 → ∀ s ∈ SubgroupNormaliser N ⊓ SubgroupNormaliser C ⊓ SubgroupNormaliser V2, ∀ t ∈ SubgroupNormaliser N ⊓ SubgroupNormaliser C ⊓ SubgroupNormaliser V2,
    CentralisesModProPResidual p N V2 (s * t * s⁻¹ * t⁻¹)
structure SubgroupTreeData.Ax2 {n : ℕ} (x : Fin n → F) (N2 N1 : Subgroup F) : Prop where
  ex : ∀ V ∈ T.VertexSubgroups N1, ∃ V' ∈ T.VertexSubgroups N2, Im p N1 V' = V
  orb : ∀ V' ∈ T.VertexSubgroups N2, ∀ V'' ∈ T.VertexSubgroups N2, Im p N1 V' ∈ T.VertexSubgroups N1 → Im p N1 V'' = Im p N1 V' →
    ∃ o ∈ LevelTreeComparison.Op p N1, V'' = cj o V'
  kernel_descends : ∀ V' ∈ T.VertexSubgroups N2, Im p N1 V' ∈ T.VertexSubgroups N1 → ∀ s ∈ SubgroupNormaliser N1, CentralisesModProPResidual p N2 V' s → CentralisesModProPResidual p N1 (Im p N1 V') s
  kernel_lifts : ∀ V' ∈ T.VertexSubgroups N2, Im p N1 V' ∈ T.VertexSubgroups N1 → ∀ s ∈ SubgroupNormaliser N2, CentralisesModProPResidual p N1 (Im p N1 V') s →
    ∃ o ∈ N1, CentralisesModProPResidual p N2 V' (o * s)
  un : (∀ V' ∈ T.VertexSubgroups N2, Im p N1 V' ∈ T.VertexSubgroups N1 → ∀ s ∈ N1, CentralisesModProPResidual p N2 V' s → s ∈ N2) →
    (∀ V' ∈ T.VertexSubgroups N2, Im p N1 V' ∈ T.VertexSubgroups N1 ∧ ∃ s : Fin (T.dg N1 (Im p N1 V') + 1) → F,
      Subgroup.closure (Set.range s) ⊔ N2 = (N1 ⊓ SubgroupNormaliser V') ⊔ N2) ∧
    ∀ C U U' : Subgroup F, T.AreEndsOfEdge N2 C U U' → T.AreEndsOfEdge N1 (Im p N1 C) (Im p N1 U) (Im p N1 U') ∧
      ∀ h ∈ SubgroupNormaliser N2 ⊓ SubgroupNormaliser N1, cj h (Im p N1 C) = Im p N1 C → cj h (Im p N1 U) = Im p N1 U → MovesTripleAs N1 h C U U'
  chE : ∀ C V1 V2 : Subgroup F, T.AreEndsOfEdge N1 C V1 V2 →
    (∃ C' U U' : Subgroup F, T.AreEndsOfEdge N2 C' U U' ∧ Im p N1 C' = C ∧ Im p N1 U = V1) ∧
    ∃ A ∈ T.VertexSubgroups N2, ∃ A' ∈ T.VertexSubgroups N2, Im p N1 A = V1 ∧ Im p N1 A' = V2 ∧
      T.Path N2 N1 (fun h : F => h ∈ SubgroupNormaliser N2 ⊓ SubgroupNormaliser N1 ∧ cj h C = C ∧ cj h V1 = V1) A A'
  chL : ∀ (j : Fin n) (f : F), ∀ V ∈ T.VertexSubgroups N1, CuspGroupAtLevel p N1 (x j) f ≤ V → ∃ A ∈ T.VertexSubgroups N2, ∃ A' ∈ T.VertexSubgroups N2,
    Im p N1 A = V ∧ CuspGroupAtLevel p N2 (x j) f ≤ A' ∧ T.Path N2 N1 (fun h : F => h ∈ SubgroupNormaliser N2 ⊓ SubgroupNormaliser N1 ∧ InC (x j) f h) A A'
def SubgroupTreeData.Ax {n : ℕ} (x : Fin n → F) (g : ℕ) : Prop := (∀ N : OpenSubgroup F, T.Ax1 p x g N) ∧
  ∀ N2 N1 : OpenSubgroup F, Nle N2 N1 → T.Ax2 p x N2 N1
end

def treeDataOfMarkedExtension {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* Γ)
    {n : ℕ} (x : Fin n → π.ker) : SubgroupTreeData π.ker where
  VertexSubgroups := LevelTreeComparison.LevelVertices π x
  Ed := LevelTreeComparison.LevelEdges π x
  dg := fun N V : Subgroup π.ker => Nat.log p (Nat.card {χ : V →* Multiplicative (ZMod p) //
    IsLocallyConstant χ ∧ ∀ d : V, (d : π.ker) ∈ LevelTreeComparison.Op p N → χ d = 1}) - 1
def OneLevelProperties : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), LevelTreeComparison.IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N : OpenSubgroup π.ker, (treeDataOfMarkedExtension p π x).Ax1 p x g N
def TwoLevelProperties : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), LevelTreeComparison.IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N2 N1 : OpenSubgroup π.ker, Nle N2 N1 → (treeDataOfMarkedExtension p π x).Ax2 p x N2 N1
def SubgroupTreeFiniteGraphs : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g n : ℕ) (x : Fin n → F) (T : SubgroupTreeData F), T.Ax p x g →
    ∃ S : Sys F n, S.Cmp p x g ∧ ∀ (N : OpenSubgroup F), ∀ V ∈ T.VertexSubgroups N, ∃ v : (S.X N).V,
      ∀ k : F, CentralisesModProPResidual p N V k → k ∈ (S.X N).K v

end
end AbsoluteGrothendieck.VertexKernelTriviality
