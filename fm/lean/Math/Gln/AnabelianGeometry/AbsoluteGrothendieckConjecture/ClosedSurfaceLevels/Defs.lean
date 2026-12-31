import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.IdentificationStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.ChainStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Statement

namespace AbsoluteGrothendieck.ClosedGroupLevels
export AbsoluteGrothendieck.LevelTreeComparison (Op nz cj Im CentralisesModProPResidual HasCharacterRank CentraliserModProPResidual₂ IsConjugacyRepresentatives GenBy Lv cE HasFiniteNormaliserOrbit Sv rs Big Mid IsStructureWithBivalentVertices TowerGroupHasNoNode₂)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsClosedProPSurfacePresentation {F : Type} [Group F] [TopologicalSpace F] {g n : ℕ} (α β : Fin g → F) (_x : Fin n → F) : Prop :=
  n = 0 ∧ SurfSys p ⊤ g (ProfiniteSurfaceLocalTheorem.tp α) (ProfiniteSurfaceLocalTheorem.tp β)

section Ar
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def H2O (π : E →* Γ) {g : ℕ} (α β : Fin g → π.ker) : Prop := ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
  ∀ e : E, (π e : padicAbsGaloisGroup p) ∈ U → NodalSurfaceGroup.ActsOnSecondHomologyBy p (ProfiniteSurfaceLocalTheorem.tp α) (ProfiniteSurfaceLocalTheorem.tp β) (MulAut.conjNormal e) (MarkedGraphOfGroups.chE π e)
def IsClosedSurfaceWeightExtension (π : E →* Γ) {g n : ℕ} (α β : Fin g → π.ker) (x : Fin n → π.ker) : Prop :=
  IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous π ∧ Function.Surjective π ∧ n = 0 ∧ 3 ≤ 2 * g + n ∧
    ProfiniteSurfaceGroupLocal.PreAll α β x ∧ H2O p π α β ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π
variable {p}
def HasFiniteProcyclicOrbit (π : E →* Γ) (N : Subgroup π.ker) : Prop :=
  ∃ (F1 : Type) (_ : Group F1) (_ : TopologicalSpace F1) (_ : IsTopologicalGroup F1) (_ : CompactSpace F1)
    (_ : T2Space F1) (_ : TotallyDisconnectedSpace F1) (q : N →* F1) (z : F1), ProfiniteSurfaceGroupLocal.Up p N q ∧ MaxCyc z ∧ HasFiniteNormaliserOrbit π q z
def HoldsOnCofinalNormalSubgroups (π : E →* Γ) : Prop := ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ U ≤ N, ProfiniteSurfaceGroupLocal.IsOpenNormalInExtension p π U ∧ HasFiniteProcyclicOrbit π U
variable (π : E →* Γ) {n : ℕ} (x : Fin n → π.ker)
variable {x} in
def LIs {N : Subgroup π.ker} (L : Lv x N) : Prop :=
  IsOpen (N : Set π.ker) ∧ ProfiniteSurfaceGroupLocal.Up p N L.q ∧ ProP p L.F1 ∧ ProfiniteSurfaceGroupLocal.ListsCuspDoubleCosets x N L.cb L.tb ∧ ProfiniteSurfaceGroupLocal.Img x L.q L.cb L.tb L.y ∧
    IsClosedProPSurfacePresentation p L.α1 L.β1 L.y ∧ L.G.Good p L.y L.g1 ∧ L.G.Rig ∧
    ∀ z : L.F1, MaxCyc z → z ∉ Cusp L.y → (HasFiniteNormaliserOrbit π L.q z ↔ ∃ e : Fin L.k, ConjCyc (L.G.c e) z)
def LevelVertices₂ (N : Subgroup π.ker) : Set (Subgroup π.ker) := {V | ∃ L : Lv x N, LIs π L ∧ V ∈ L.vt}
def LevelEdges₂ (N : Subgroup π.ker) : Set (Subgroup π.ker) := {C | ∃ L : Lv x N, LIs π L ∧ C ∈ L.ed}
def LevelCusps₂ (N : Subgroup π.ker) : Set (Subgroup π.ker) := {C | ∃ L : Lv x N, LIs π L ∧ C ∈ L.cu}
def LevelFlags₂ (N : Subgroup π.ker) : Set (Subgroup π.ker) := LevelEdges₂ π x N ∪ LevelCusps₂ π x N
structure Chain (N N' V X : Subgroup π.ker) (m : ℕ) (A : Fin (m + 1) → Subgroup π.ker)
    (B : Fin m → Subgroup π.ker) (X' : Subgroup π.ker) : Prop where
  vt : ∀ i : Fin (m + 1), A i ∈ LevelVertices₂ π x N'
  ed : ∀ i : Fin m, B i ∈ LevelEdges₂ π x N' ∧ B i ≤ A i.castSucc ∧ B i ≤ A i.succ ∧ A i.castSucc ≠ A i.succ ∧ Im p N (B i) = X
  inj : ∀ (i j : Fin m), ∀ o ∈ Op p N, B j = cj o (B i) → i = j
  fst : Im p N (A 0) = V
  mid : ∀ i : Fin (m + 1), i ≠ 0 → i ≠ Fin.last m → Im p N (A i) = X
  lastE : X ∈ LevelEdges₂ π x N → m ≠ 0 ∧ X' = ⊥ ∧ Im p N (A (Fin.last m)) ∈ LevelVertices₂ π x N ∧ Im p N (A (Fin.last m)) ≠ V ∧
    X ≤ Im p N (A (Fin.last m))
  lastC : X ∈ LevelCusps₂ π x N → (m ≠ 0 → Im p N (A (Fin.last m)) = X) ∧ X' ∈ LevelCusps₂ π x N' ∧ X' ≤ A (Fin.last m) ∧
    Im p N X' = X
def LsF (N V A O : Subgroup π.ker) {m : ℕ} (z : Fin m → A) (X : Fin m → Subgroup π.ker) : Prop :=
  (∀ j : Fin m, X j ∈ LevelFlags₂ π x N ∧ X j ≤ V ∧ A ⊓ nz (X j) = Cyc (z j : π.ker) ⊔ O) ∧
  ∀ Y ∈ LevelFlags₂ π x N, Y ≤ V → ∃! j : Fin m, ∃ a ∈ A, Y = cj a (X j)
def Tw (N V : Subgroup π.ker) {KK : Type} [Field KK] [Algebra (Qb p) KK] (ac : Sv π N V →* RingAut KK) : Prop :=
  (∀ e : Sv π N V, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) (ac e : KK ≃+* KK)) ∧ (∀ w : KK, IsOpen {e : Sv π N V | ac e w = w}) ∧
  ∃ (h : ∀ a : V, ((a : π.ker) : E) ∈ Sv π N V) (g m : ℕ) (z : Fin m → V) (X : Fin m → Subgroup π.ker),
    LsF π x N V V (Op p N) z X ∧ ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) (rs π ac V h) ((Op p N).subgroupOf V) z g ∧
      HasCharacterRank p (Op p N) V (2 * g + m - 1)
def NoK (A N' : Subgroup π.ker) : Prop := ∀ V' ∈ LevelVertices₂ π x N', ∀ s ∈ A, CentralisesModProPResidual p N' V' s → s ∈ Op p N'
def Ends (N C V1 V2 : Subgroup π.ker) : Prop :=
  C ∈ LevelEdges₂ π x N ∧ V1 ∈ LevelVertices₂ π x N ∧ V2 ∈ LevelVertices₂ π x N ∧ V1 ≠ V2 ∧ C ≤ V1 ∧ C ≤ V2
def Inv (A N' C : Subgroup π.ker) : Prop :=
  ∃ s ∈ A, ∃ V1 V2 : Subgroup π.ker, Ends π x N' C V1 V2 ∧ cj s C = C ∧ cj s V1 = V2
def HasNontrivialFlagStabiliser (N N' V' : Subgroup π.ker) : Prop :=
  V' ∈ LevelVertices₂ π x N' ∧ ∃ X' ∈ LevelFlags₂ π x N', X' ≤ V' ∧ Im p N X' ≠ Op p N
end Ar

end
end AbsoluteGrothendieck.ClosedGroupLevels
