import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Statement

namespace AbsoluteGrothendieck.LevelTreeComparison
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Gp
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
def Op (N : Subgroup F) : Subgroup F :=
  (⨅ V : {V : Subgroup N // V.Normal ∧ IsOpen (V : Set N) ∧ ∃ a : ℕ, V.index = p ^ a}, V.1).map N.subtype
abbrev nz (X : Subgroup F) : Subgroup F := Subgroup.normalizer (X : Set F)
def cj (f : F) (X : Subgroup F) : Subgroup F := X.map (MulAut.conj f).toMonoidHom
def Im (N X : Subgroup F) : Subgroup F := (N ⊓ nz X) ⊔ Op p N
def CentralisesModProPResidual (N V : Subgroup F) (s : F) : Prop := s ∈ nz N ∧ ∀ d ∈ V, s * d * s⁻¹ * d⁻¹ ∈ Op p N
def HasCharacterRank (O V : Subgroup F) (m : ℕ) : Prop :=
  Nat.card {χ : V →* Multiplicative (ZMod p) // IsLocallyConstant χ ∧ ∀ d : V, (d : F) ∈ O → χ d = 1} = p ^ m
def CentraliserModProPResidual₂ (N V : Subgroup F) : Subgroup F := Subgroup.closure {s : F | CentralisesModProPResidual p N V s}
def IsConjugacyRepresentatives (S : Set (Subgroup F)) (A : Subgroup F) {m : ℕ} (r : Fin m → Subgroup F) : Prop :=
  (∀ i : Fin m, r i ∈ S) ∧ ∀ W ∈ S, ∃! i : Fin m, ∃ u ∈ A, W = cj u (r i)
def GenBy (A O : Subgroup F) (m : ℕ) : Prop :=
  ∃ y : Fin m → F, (Subgroup.closure (Set.range y) ⊔ O).topologicalClosure = A

structure Lv {n : ℕ} (x : Fin n → F) (N : Subgroup F) where
  F1 : Type
  [i1 : Group F1]
  [i2 : TopologicalSpace F1]
  [i3 : IsTopologicalGroup F1]
  [i4 : CompactSpace F1]
  [i5 : T2Space F1]
  [i6 : TotallyDisconnectedSpace F1]
  q : N →* F1
  g1 : ℕ
  n1 : ℕ
  α1 : Fin g1 → F1
  β1 : Fin g1 → F1
  y : Fin n1 → F1
  cb : Fin n1 → Fin n
  tb : Fin n1 → F
  k : ℕ
  G : MarkedGraphOfGroups.CuspidalGraphOfGroups F1 k n1
attribute [instance] Lv.i1 Lv.i2 Lv.i3 Lv.i4 Lv.i5 Lv.i6

namespace Lv
variable {n : ℕ} {x : Fin n → F} {N : Subgroup F} (L : Lv x N)
def pre (D : Subgroup L.F1) : Subgroup F := (D.comap L.q).map N.subtype
def vt : Set (Subgroup F) := {V | ∃ (v : Fin (L.G.r + 1)) (f : L.F1), V = L.pre (cj f (L.G.D v))}
def ed : Set (Subgroup F) := {C | ∃ (e : Fin L.k) (f : L.F1), C = L.pre (cj f (Cyc (L.G.c e)))}
def cu : Set (Subgroup F) := {C | ∃ (j : Fin L.n1) (f : L.F1), C = L.pre (cj f (Cyc (L.y j)))}
end Lv
end Gp

section Ar
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def IsMarkedProfiniteSurfaceExtension (π : E →* Γ) {g n : ℕ} (α β : Fin g → π.ker) (x : Fin n → π.ker) : Prop :=
  IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous π ∧ Function.Surjective π ∧ 1 ≤ n ∧ 3 ≤ 2 * g + n ∧
    ProfiniteSurfaceGroupLocal.PreAll α β x ∧ ProfiniteSurfaceGroupLocal.MkAll p π x ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π
variable {p}
def cE (π : E →* Γ) (e : E) (X : Subgroup π.ker) : Subgroup π.ker :=
  X.map (MulAut.conjNormal e : MulAut π.ker).toMonoidHom
variable (π : E →* Γ) {n : ℕ} (x : Fin n → π.ker)
def HasFiniteNormaliserOrbit {N : Subgroup π.ker} {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] (q : N →* F1)
    (z : F1) : Prop := ∃ S : Finset F1, ∀ e ∈ MarkedGraphOfGroups.ExtensionNormaliser π N, ∀ u u' : N, q u = z →
      (u' : π.ker) = MulAut.conjNormal e (u : π.ker) → ∃ s ∈ S, ConjCyc s (q u')
variable {x} in
def Lv.IsProPLevelWithTree {N : Subgroup π.ker} (L : Lv x N) : Prop :=
  IsOpen (N : Set π.ker) ∧ ProfiniteSurfaceGroupLocal.Up p N L.q ∧ ProP p L.F1 ∧ ProfiniteSurfaceGroupLocal.ListsCuspDoubleCosets x N L.cb L.tb ∧ ProfiniteSurfaceGroupLocal.Img x L.q L.cb L.tb L.y ∧
    MarkSys p L.α1 L.β1 L.y ∧ L.G.Good p L.y L.g1 ∧ L.G.Rig ∧
    ∀ z : L.F1, MaxCyc z → z ∉ Cusp L.y → (HasFiniteNormaliserOrbit π L.q z ↔ ∃ e : Fin L.k, ConjCyc (L.G.c e) z)
def LevelVertices (N : Subgroup π.ker) : Set (Subgroup π.ker) := {V | ∃ L : Lv x N, L.IsProPLevelWithTree π ∧ V ∈ L.vt}
def LevelEdges (N : Subgroup π.ker) : Set (Subgroup π.ker) := {C | ∃ L : Lv x N, L.IsProPLevelWithTree π ∧ C ∈ L.ed}
def LevelCusps (N : Subgroup π.ker) : Set (Subgroup π.ker) := {C | ∃ L : Lv x N, L.IsProPLevelWithTree π ∧ C ∈ L.cu}
def LevelFlags (N : Subgroup π.ker) : Set (Subgroup π.ker) := LevelEdges π x N ∪ LevelCusps π x N
structure Chain (N N' V X : Subgroup π.ker) (m : ℕ) (A : Fin (m + 1) → Subgroup π.ker)
    (B : Fin m → Subgroup π.ker) (X' : Subgroup π.ker) : Prop where
  vt : ∀ i : Fin (m + 1), A i ∈ LevelVertices π x N'
  ed : ∀ i : Fin m, B i ∈ LevelEdges π x N' ∧ B i ≤ A i.castSucc ∧ B i ≤ A i.succ ∧ A i.castSucc ≠ A i.succ ∧ Im p N (B i) = X
  inj : ∀ (i j : Fin m), ∀ o ∈ Op p N, B j = cj o (B i) → i = j
  fst : Im p N (A 0) = V
  mid : ∀ i : Fin (m + 1), i ≠ 0 → i ≠ Fin.last m → Im p N (A i) = X
  lastE : X ∈ LevelEdges π x N → m ≠ 0 ∧ X' = ⊥ ∧ Im p N (A (Fin.last m)) ∈ LevelVertices π x N ∧ Im p N (A (Fin.last m)) ≠ V ∧
    X ≤ Im p N (A (Fin.last m))
  lastC : X ∈ LevelCusps π x N → (m ≠ 0 → Im p N (A (Fin.last m)) = X) ∧ X' ∈ LevelCusps π x N' ∧ X' ≤ A (Fin.last m) ∧
    Im p N X' = X
def Sv (N V : Subgroup π.ker) : Subgroup E := MarkedGraphOfGroups.ExtensionNormaliser π N ⊓ MarkedGraphOfGroups.ExtensionNormaliser π V
def rs {S : Subgroup E} {KK : Type} [Field KK] (ac : S →* RingAut KK) (A : Subgroup π.ker)
    (h : ∀ a : A, ((a : π.ker) : E) ∈ S) : A →* RingAut KK :=
  ac.comp ((π.ker.subtype.comp A.subtype).codRestrict S h)
def LsF (N V A O : Subgroup π.ker) {m : ℕ} (z : Fin m → A) (X : Fin m → Subgroup π.ker) : Prop :=
  (∀ j : Fin m, X j ∈ LevelFlags π x N ∧ X j ≤ V ∧ A ⊓ nz (X j) = Cyc (z j : π.ker) ⊔ O) ∧
  ∀ Y ∈ LevelFlags π x N, Y ≤ V → ∃! j : Fin m, ∃ a ∈ A, Y = cj a (X j)
def Tw (N V : Subgroup π.ker) {KK : Type} [Field KK] [Algebra (Qb p) KK] (ac : Sv π N V →* RingAut KK) : Prop :=
  (∀ e : Sv π N V, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) (ac e : KK ≃+* KK)) ∧ (∀ w : KK, IsOpen {e : Sv π N V | ac e w = w}) ∧
  ∃ (h : ∀ a : V, ((a : π.ker) : E) ∈ Sv π N V) (g m : ℕ) (z : Fin m → V) (X : Fin m → Subgroup π.ker),
    LsF π x N V V (Op p N) z X ∧ ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) (rs π ac V h) ((Op p N).subgroupOf V) z g ∧
      HasCharacterRank p (Op p N) V (2 * g + m - 1)
def NoK (A N' : Subgroup π.ker) : Prop := ∀ V' ∈ LevelVertices π x N', ∀ s ∈ A, CentralisesModProPResidual p N' V' s → s ∈ Op p N'
def Ends (N C V1 V2 : Subgroup π.ker) : Prop :=
  C ∈ LevelEdges π x N ∧ V1 ∈ LevelVertices π x N ∧ V2 ∈ LevelVertices π x N ∧ V1 ≠ V2 ∧ C ≤ V1 ∧ C ≤ V2
def Inv (A N' C : Subgroup π.ker) : Prop :=
  ∃ s ∈ A, ∃ V1 V2 : Subgroup π.ker, Ends π x N' C V1 V2 ∧ cj s C = C ∧ cj s V1 = V2
def HasNonvanishingFlag (N N' V' : Subgroup π.ker) : Prop :=
  V' ∈ LevelVertices π x N' ∧ ∃ X' ∈ LevelFlags π x N', X' ≤ V' ∧ Im p N X' ≠ Op p N
end Ar

end
end AbsoluteGrothendieck.LevelTreeComparison
