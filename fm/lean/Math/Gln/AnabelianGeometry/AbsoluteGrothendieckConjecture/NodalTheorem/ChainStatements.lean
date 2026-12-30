import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.ChainStatements

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsOpenNormalInExtension)
open AbsoluteGrothendieck.LevelTreeComparison (Op nz cj Im HasCharacterRank LevelVertices LevelEdges LevelCusps LevelFlags Sv Tw)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure In : Prop where
  lvl : LevelTreeComparison.LevelTrees p
  one : LevelTreeComparison.OneCaseStatement p
  tw : LevelTreeComparison.TwistedConjugationAction p
  cmp : LevelTreeComparison.TreeComparison p
  towerComparison₄ : LevelTreeComparison.TowerComparison p
  rh : LevelTreeComparison.RiemannHurwitzFormula p
  un : LevelTreeComparison.LevelExtensionStatement p
  f : LevelTreeComparison.LevelVertexKernelProperty p

section
variable {p} {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (π : E →* Γ) {k n : ℕ} (x : Fin n → π.ker)
structure Fam (N : Subgroup π.ker) {r : ℕ} (vx : GraphFlag k n → Fin (r + 1)) (V : Fin (r + 1) → Subgroup π.ker)
    (X : GraphFlag k n → Subgroup π.ker) (t : Fin k → π.ker) : Prop where
  vt : ∀ v : Fin (r + 1), V v ∈ LevelVertices π x N
  ed : ∀ (e : Fin k) (s : Bool), X (Sum.inl (e, s)) ∈ LevelEdges π x N
  cu : ∀ j : Fin n, ∃ f : π.ker, X (Sum.inr j) = (Cyc (f * x j * f⁻¹) ⊓ N) ⊔ Op p N
  le : ∀ b : GraphFlag k n, X b ≤ V (vx b)
  te : ∀ e : Fin k, X (Sum.inl (e, true)) = cj (t e) (X (Sum.inl (e, false)))
  ne : ∀ e : Fin k, V (vx (Sum.inl (e, true))) ≠ cj (t e) (V (vx (Sum.inl (e, false))))
  allV : ∀ W ∈ LevelVertices π x N, ∃! v : Fin (r + 1), ∃ f : π.ker, W = cj f (V v)
  allF : ∀ W ∈ LevelVertices π x N, ∀ Y ∈ LevelFlags π x N, Y ≤ W → ∃! b : GraphFlag k n, ∃ f : π.ker, W = cj f (V (vx b)) ∧ Y = cj f (X b)
  normaliser_le : ∀ b : GraphFlag k n, nz (X b) ≤ nz (V (vx b))
def Rks (S : Sk k n) (V : Fin (S.r + 1) → Subgroup π.ker) : Prop := ∀ v : Fin (S.r + 1),
  HasCharacterRank p (Op p ⊤) (Im p ⊤ (V v)) (2 * S.gv v + S.nv v - 2 + 1)
def ChainLiesOver (N : Subgroup π.ker) {r : ℕ} (V V' : Fin (r + 1) → Subgroup π.ker) (X X' : GraphFlag k n → Subgroup π.ker)
    (t t' : Fin k → π.ker) : Prop :=
  (∀ v : Fin (r + 1), Im p N (V' v) = V v ∧ nz (V' v) ⊔ Op p N = nz (V v)) ∧
  (∀ b : GraphFlag k n, Im p N (X' b) = X b ∧ nz (X' b) ⊔ Op p N = nz (X b)) ∧ ∀ e : Fin k, t' e * (t e)⁻¹ ∈ Op p N
def IsLevelOfStabilisers {S : Sk k n} (L : Lev π S) (N : Subgroup π.ker) (V : Fin (S.r + 1) → Subgroup π.ker)
    (X : GraphFlag k n → Subgroup π.ker) (t : Fin k → π.ker) : Prop :=
  L.R = Op p N ∧ (∀ b : GraphFlag k n, L.J b = nz (X b)) ∧ L.t = t ∧ ∀ v : Fin (S.r + 1), L.D v = nz (V v) ∧
    ExtensionNormaliser π (L.D v) = Sv π N (V v) ∧ ∃ ac : Sv π N (V v) →* RingAut (L.KK v), Tw π x N (V v) ac ∧
      ∀ (e : ExtensionNormaliser π (L.D v)) (e' : Sv π N (V v)), (e : E) = e' → L.ac v e = ac e'
end

def Base_Cut : Prop := In p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), LevelTreeComparison.IsMarkedProfiniteSurfaceExtension p π α β x →
    ∃ (k : ℕ) (S : Sk k n) (V : Fin (S.r + 1) → Subgroup π.ker) (X : GraphFlag k n → Subgroup π.ker) (t : Fin k → π.ker),
      S.IsHyperbolicOfGenus g ∧ Fam π x ⊤ S.vx V X t ∧ Rks π S V
def Up_Cut : Prop := In p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k r : ℕ) (vx : GraphFlag k n → Fin (r + 1)) (N N' : Subgroup π.ker)
    (V : Fin (r + 1) → Subgroup π.ker) (X : GraphFlag k n → Subgroup π.ker) (t : Fin k → π.ker), LevelTreeComparison.IsMarkedProfiniteSurfaceExtension p π α β x →
    IsOpenNormalInExtension p π N → IsOpenNormalInExtension p π N' → N' ≤ N → Fam π x N vx V X t →
    ∃ (V' : Fin (r + 1) → Subgroup π.ker) (X' : GraphFlag k n → Subgroup π.ker) (t' : Fin k → π.ker),
      Fam π x N' vx V' X' t' ∧ ChainLiesOver π N V V' X X' t t'
def LevelFieldsStatement : Prop := In p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (S : Sk k n) (N : Subgroup π.ker)
    (V : Fin (S.r + 1) → Subgroup π.ker) (X : GraphFlag k n → Subgroup π.ker) (t : Fin k → π.ker), LevelTreeComparison.IsMarkedProfiniteSurfaceExtension p π α β x →
    IsOpenNormalInExtension p π N → (∀ v : Fin (S.r + 1), 3 ≤ 2 * S.gv v + S.nv v) → Fam π x N S.vx V X t → Rks π S V →
    ∃ L : Lev π S, IsLevelOfStabilisers π x L N V X t ∧ L.IsFieldData
def LevelGroupsStatement : Prop := In p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (S : Sk k n) (N : Subgroup π.ker)
    (V : Fin (S.r + 1) → Subgroup π.ker) (X : GraphFlag k n → Subgroup π.ker) (t : Fin k → π.ker) (L : Lev π S),
    LevelTreeComparison.IsMarkedProfiniteSurfaceExtension p π α β x → IsOpenNormalInExtension p π N → Fam π x N S.vx V X t → IsLevelOfStabilisers π x L N V X t → L.IsGroupData x

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem
