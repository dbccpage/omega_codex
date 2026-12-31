import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.IntermediateStatements02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.LevelGraphProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements

namespace AbsoluteGrothendieck.LeglessGraphSystems
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ HasCharacterRank IsConjugacyRepresentatives)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (T : SubgroupTreeData F)
def cA (φ : MulAut F) (X : Subgroup F) : Subgroup F := X.map φ.toMonoidHom
def InvertsEdge (A N' C : Subgroup F) : Prop := ∃ s ∈ A, ∃ V1 V2 : Subgroup F, T.AreEndsOfEdge N' C V1 V2 ∧ cj s C = C ∧ cj s V1 = V2
def HasNontrivialEdgeStabiliser (N N' V' : Subgroup F) : Prop := V' ∈ T.VertexSubgroups N' ∧ ∃ X' ∈ T.Ed N', X' ≤ V' ∧ Im p N X' ≠ LevelTreeComparison.Op p N
structure OperatorSystem (E : Type) [Group E] (κ : E →* MulAut F) (ι : F →* E) : Prop where
  cont : ∀ e : E, Continuous (κ e)
  inn : ∀ f y : F, κ (ι f) y = f * y * f⁻¹
  eqv : ∀ (e : E) (f : F), ι (κ e f) = e * ι f * e⁻¹
structure SubgroupGraphEquivariance {E : Type} [Group E] (κ : E →* MulAut F) (ι : F →* E) (σ : E) (u : ℤ_[p]) (N : Subgroup F) : Prop where
  eV : ∀ e : E, PreservesSubgroup (κ e) N → ∀ V ∈ T.VertexSubgroups N, cA (κ e) V ∈ T.VertexSubgroups N
  eE : ∀ e : E, PreservesSubgroup (κ e) N → ∀ C ∈ T.Ed N, cA (κ e) C ∈ T.Ed N
  ends : ∀ C ∈ T.Ed N, ∃ V1 V2 : Subgroup F, T.AreEndsOfEdge N C V1 V2
  flag : ∀ V ∈ T.VertexSubgroups N, ∃ C ∈ T.Ed N, C ≤ V
  ne : (T.VertexSubgroups N).Nonempty
  rk : ∀ V ∈ T.VertexSubgroups N, HasCharacterRank p (LevelTreeComparison.Op p N) V (T.dg N V + 1)
  cl : ∀ V ∈ T.VertexSubgroups N, IsClosed (V : Set F)
  cyc : ∀ C V1 V2 : Subgroup F, T.AreEndsOfEdge N C V1 V2 → ∀ A : Subgroup F, IsOpen (A : Set F) → A ≤ SubgroupNormaliser N →
    ∃ ν ∈ A ⊓ SubgroupNormaliser C ⊓ SubgroupNormaliser V2, ∀ s ∈ A ⊓ SubgroupNormaliser C ⊓ SubgroupNormaliser V2, ∃ c ∈ Cyc ν, CentralisesModProPResidual p N V2 (s * c⁻¹)
  sm : ∃ j : ℕ, (∀ f : F, κ (σ ^ p ^ j) f * f⁻¹ ∈ N) ∧ ∀ C V1 V2 : Subgroup F, T.AreEndsOfEdge N C V1 V2 → ∃ m ∈ N,
    cA (κ (σ ^ p ^ j)) C = cj m C ∧ cA (κ (σ ^ p ^ j)) V1 = cj m V1 ∧ cA (κ (σ ^ p ^ j)) V2 = cj m V2
  chi : ∀ C V1 V2 : Subgroup F, T.AreEndsOfEdge N C V1 V2 → ∀ (m : F) (i : ℕ), PreservesSubgroup (κ (ι m * σ ^ i)) N →
    PreservesSubgroup (κ (ι m * σ ^ i)) C → PreservesSubgroup (κ (ι m * σ ^ i)) V2 → ∀ (k : ℕ) (ψ : N →* Multiplicative (ZMod (p ^ k))),
      IsLocallyConstant ψ → ∀ c c' : N, (c : F) ∈ C → (c' : F) = κ (ι m * σ ^ i) c →
        ψ c' = ψ c ^ (PadicInt.toZModPow k (u ^ i)).val
open Classical in
structure SubgroupGraphTransition (g : ℕ) (N' N : Subgroup F) : Prop where
  tri : ∀ V' ∈ T.VertexSubgroups N', Im p N V' ∈ T.VertexSubgroups N ∨ Im p N V' ∈ T.Ed N ∨ Im p N V' = LevelTreeComparison.Op p N
  dead : ∀ C : Subgroup F, InvertsEdge T N N' C → Im p N C = LevelTreeComparison.Op p N
  fix : ∀ X ∈ T.Ed N', ∀ V ∈ T.VertexSubgroups N', X ≤ V → ¬ InvertsEdge T N N' X → N ⊓ SubgroupNormaliser X ≤ SubgroupNormaliser V
  image_eq_of_trivial_edge_stabilisers : ∀ V' ∈ T.VertexSubgroups N', ¬ HasNontrivialEdgeStabiliser p T N N' V' → Im p N V' = LevelTreeComparison.Op p N
  con : ∀ f : Subgroup F → Prop, (∀ W ∈ T.VertexSubgroups N', ∀ u ∈ N, f (cj u W) ↔ f W) →
    (∀ X V1 V2 : Subgroup F, T.AreEndsOfEdge N' X V1 V2 → Im p N X ≠ LevelTreeComparison.Op p N → (f V1 ↔ f V2)) →
    ∀ V1 V2 : Subgroup F, HasNontrivialEdgeStabiliser p T N N' V1 → HasNontrivialEdgeStabiliser p T N N' V2 → (f V1 ↔ f V2)
  mid : ∀ V' ∈ T.VertexSubgroups N', Im p N V' ∈ T.Ed N → ∃ X1 X2 : Subgroup F,
    ∀ Y ∈ T.Ed N', Y ≤ V' → Im p N Y ≠ LevelTreeComparison.Op p N → ∃ o ∈ N ⊓ SubgroupNormaliser V', Y = cj o X1 ∨ Y = cj o X2
  cnt : ∀ (a b : ℕ) (V : Fin a → Subgroup F) (C : Fin b → Subgroup F), IsConjugacyRepresentatives (T.VertexSubgroups N') N V → IsConjugacyRepresentatives (T.Ed N') N C →
    (Finset.univ.filter fun j : Fin b => ¬ InvertsEdge T N N' (C j) ∧ Im p N (C j) = LevelTreeComparison.Op p N).card =
      (Finset.univ.filter fun i : Fin a => ¬ HasNontrivialEdgeStabiliser p T N N' (V i)).card
  eqa : ∀ (a b : ℕ) (V : Fin a → Subgroup F) (C : Fin b → Subgroup F) (h : Fin a → ℕ), IsConjugacyRepresentatives (T.VertexSubgroups N') N V →
    IsConjugacyRepresentatives (T.Ed N') N C → (∀ i : Fin a, HasCharacterRank p (LevelTreeComparison.Op p N') (N ⊓ SubgroupNormaliser (V i)) (h i)) →
    ∑ i : Fin a, h i = N.index * (2 * g - 2) + a + (Finset.univ.filter fun j : Fin b => InvertsEdge T N N' (C j)).card
structure SubgroupGraphAllLevels (g : ℕ) {E : Type} [Group E] (κ : E →* MulAut F) (ι : F →* E) (σ : E) (u : ℤ_[p]) : Prop where
  odd : p ≠ 2
  operatorDatum : OperatorSystem E κ ι
  tor : ∀ j : ℕ, 0 < j → u ^ j ≠ 1
  one : ∀ N : OpenSubgroup F, SubgroupGraphEquivariance p T κ ι σ u N
  two : ∀ N' N : OpenSubgroup F, Nle N' N → SubgroupGraphTransition p T g N' N

omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem cA_cj_eq_cj_cA (φ : MulAut F) (u : F) (X : Subgroup F) : cA φ (cj u X) = cj (φ u) (cA φ X) := by
  unfold cA cj
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext y
  simp
variable {p T}
theorem en_cA_of_kp {E : Type} [Group E] {κ : E →* MulAut F} {ι : F →* E} {σ : E} {u : ℤ_[p]} {N : Subgroup F}
    (b : SubgroupGraphEquivariance p T κ ι σ u N) {e : E} (he : PreservesSubgroup (κ e) N) {C V1 V2 : Subgroup F} (h : T.AreEndsOfEdge N C V1 V2) :
    T.AreEndsOfEdge N (cA (κ e) C) (cA (κ e) V1) (cA (κ e) V2) :=
  ⟨b.eE e he _ h.1, b.eV e he _ h.2.1, b.eV e he _ h.2.2.1,
    fun h' => h.2.2.2.1 (Subgroup.map_injective (f := (κ e).toMonoidHom) (κ e).injective h'),
    Subgroup.map_mono h.2.2.2.2.1, Subgroup.map_mono h.2.2.2.2.2⟩
open Classical in
def actOf {g : ℕ} (a : T.Ax p (nil F) g) {E : Type} [Group E] {κ : E →* MulAut F} {ι : F →* E} {σ : E} {u : ℤ_[p]}
    (b : SubgroupGraphAllLevels p T g κ ι σ u) : Act (sysOf a) where
  E := E
  κ := κ
  ι := ι
  ev := fun (N : OpenSubgroup F) (e : E) => if he : PreservesSubgroup (κ e) N then
    (Quotient.map (fun V : T.VertexSubgroups N => (⟨cA (κ e) V.1, (b.one N).eV e he _ V.2⟩ : T.VertexSubgroups N)) fun _ _ ⟨m, hm, h⟩ =>
      ⟨κ e m, (he m).2 hm, by
        show cA (κ e) _ = cj _ (cA (κ e) _)
        rw [h, cA_cj_eq_cj_cA]⟩ : T.VertexClasses₂ N → T.VertexClasses₂ N) else id
  ed := fun (N : OpenSubgroup F) (e : E) => if he : PreservesSubgroup (κ e) N then
    (Quotient.map (fun t : T.EdgesWithEnds N => (⟨(cA (κ e) t.1.1, cA (κ e) t.1.2.1, cA (κ e) t.1.2.2),
      en_cA_of_kp (b.one N) he t.2⟩ : T.EdgesWithEnds N)) fun _ _ ⟨m, hm, h⟩ =>
      ⟨κ e m, (he m).2 hm, by
        show (_, _, _) = conjSubgroupTriple _ (_, _, _)
        rw [h]
        simp only [conjSubgroupTriple, cA_cj_eq_cj_cA]⟩ : T.DartClasses N → T.DartClasses N) else id
open Classical in
theorem operator_apply_vertex_mk {g : ℕ} (a : T.Ax p (nil F) g) {E : Type} [Group E] {κ : E →* MulAut F} {ι : F →* E} {σ : E}
    {u : ℤ_[p]} (b : SubgroupGraphAllLevels p T g κ ι σ u) (N : OpenSubgroup F) {e : E} (he : PreservesSubgroup (κ e) N) (V : Subgroup F)
    (hV : V ∈ T.VertexSubgroups N) : (actOf a b).ev N e (T.mv N V hV) = T.mv N (cA (κ e) V) ((b.one N).eV e he V hV) :=
  (congrFun (dif_pos he) _).trans rfl
open Classical in
theorem operator_apply_dart_mk {g : ℕ} (a : T.Ax p (nil F) g) {E : Type} [Group E] {κ : E →* MulAut F} {ι : F →* E} {σ : E}
    {u : ℤ_[p]} (b : SubgroupGraphAllLevels p T g κ ι σ u) (N : OpenSubgroup F) {e : E} (he : PreservesSubgroup (κ e) N) (C U U' : Subgroup F)
    (hC : T.AreEndsOfEdge N C U U') : (actOf a b).ed N e (T.md N C U U' hC) =
      T.md N (cA (κ e) C) (cA (κ e) U) (cA (κ e) U') (en_cA_of_kp (b.one N) he hC) :=
  (congrFun (dif_pos he) _).trans rfl
def res (T : SubgroupTreeData F) (N0 : Subgroup F) : SubgroupTreeData N0 where
  VertexSubgroups := fun N : Subgroup N0 => {V | V.map N0.subtype ∈ T.VertexSubgroups (N.map N0.subtype)}
  Ed := fun N : Subgroup N0 => {V | V.map N0.subtype ∈ T.Ed (N.map N0.subtype)}
  dg := fun N V : Subgroup N0 => T.dg (N.map N0.subtype) (V.map N0.subtype)
end

def OperatorActionAndEdges : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (T : SubgroupTreeData F) (a : T.Ax p (nil F) g) (E : Type) [Group E]
    (κ : E →* MulAut F) (ι : F →* E) (σ : E) (u : ℤ_[p]) (b : SubgroupGraphAllLevels p T g κ ι σ u),
    (actOf a b).Ok ∧ (actOf a b).Small p σ ∧ (∀ N : OpenSubgroup F, Nonempty ((sysOf a).X N).Dt) ∧ DartStabiliserCyclic (sysOf a) ∧
      ∀ B : OpenSubgroup F, ∃ T0 : Finset F, Edge (sysOf a) p (κ σ) B T0
def ReturnPathsExist : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (T : SubgroupTreeData F) (a : T.Ax p (nil F) g) (E : Type) [Group E]
    (κ : E →* MulAut F) (ι : F →* E) (σ : E) (u : ℤ_[p]) (b : SubgroupGraphAllLevels p T g κ ι σ u), (actOf a b).Ok → (actOf a b).Ret p
def PrimeOrderCountFormula : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (T : SubgroupTreeData F) (a : T.Ax p (nil F) g) (E : Type) [Group E]
    (κ : E →* MulAut F) (ι : F →* E) (σ : E) (u : ℤ_[p]) (b : SubgroupGraphAllLevels p T g κ ι σ u), (actOf a b).Ok → (actOf a b).PrimeOrderElementCount p g
def Res_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g g0 : ℕ) (T : SubgroupTreeData F) (N0 : OpenSubgroup F) (E : Type) [Group E]
    (κ : E →* MulAut F) (ι : F →* E) (σ : E) (u : ℤ_[p]), p ≠ 2 → OperatorSystem E κ ι → (∀ j : ℕ, 0 < j → u ^ j ≠ 1) →
    PreservesSubgroup (κ σ) N0 → 2 * g0 - 2 = (N0 : Subgroup F).index * (2 * g - 2) →
    (∀ N : OpenSubgroup F, N ≤ N0 → T.Ax1 p (nil F) g N ∧ SubgroupGraphEquivariance p T κ ι σ u N) →
    (∀ N' N : OpenSubgroup F, N ≤ N0 → Nle N' N → T.Ax2 p (nil F) N' N ∧ SubgroupGraphTransition p T g N' N) →
    (res T N0).Ax p (nil (N0 : Subgroup F)) g0 ∧ ∃ (E0 : Type) (_ : Group E0) (κ0 : E0 →* MulAut (N0 : Subgroup F))
      (ι0 : (N0 : Subgroup F) →* E0) (σ0 : E0), SubgroupGraphAllLevels p (res T N0) g0 κ0 ι0 σ0 u

def td0 {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* Γ)
    (x : Fin 0 → π.ker) : SubgroupTreeData π.ker where
  VertexSubgroups := ClosedGroupLevels.LevelVertices₂ π x
  Ed := ClosedGroupLevels.LevelEdges₂ π x
  dg := fun N V : Subgroup π.ker => Nat.log p (Nat.card {χ : V →* Multiplicative (ZMod p) //
    IsLocallyConstant χ ∧ ∀ d : V, (d : π.ker) ∈ LevelTreeComparison.Op p N → χ d = 1}) - 1
structure In : Prop where
  lvl : ClosedGroupLevels.LevelTrees p
  one : ClosedGroupLevels.OneCaseStatement p
  k : ClosedGroupLevels.LevelKernelGroupsStatement p
  cmp : ClosedGroupLevels.TreeComparison p
  rh : ClosedGroupLevels.RiemannHurwitzFormula p
  un : ClosedGroupLevels.LevelExtensionStatement p
  nde : ClosedGroupLevels.LevelNodeIffTree p
  below : ClosedGroupLevels.NodeBelowLevel p
  eqa : ClosedGroupLevels.CompatibleCharacterCountEq p
  cnt : ClosedGroupLevels.OrbitCountBound p
  chi : ClosedGroupLevels.CyclotomicCharacterLaws p
  dead : ClosedGroupLevels.InvertedEdgeVanishes p
  eq : ClosedGroupLevels.Eq_Cut p
  id : ClosedGroupLevels.Id_Cut p
def OneAndTwoLevelProperties : Prop := In p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (α β : Fin g → π.ker), ClosedGroupLevels.IsClosedSurfaceWeightExtension p π α β (nil π.ker) →
    (∀ N : OpenSubgroup π.ker, ClosedGroupLevels.HasFiniteProcyclicOrbit π (N : Subgroup π.ker) → (td0 p π (nil π.ker)).Ax1 p (nil π.ker) g N) ∧
    ∀ N' N : OpenSubgroup π.ker, ClosedGroupLevels.HasFiniteProcyclicOrbit π (N' : Subgroup π.ker) → ClosedGroupLevels.HasFiniteProcyclicOrbit π (N : Subgroup π.ker) → Nle N' N →
      (td0 p π (nil π.ker)).Ax2 p (nil π.ker) N' N ∧ SubgroupGraphTransition p (td0 p π (nil π.ker)) g N' N
def LevelTreeOperatorExists : Prop := In p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (α β : Fin g → π.ker) (N0 : OpenSubgroup π.ker), ClosedGroupLevels.IsClosedSurfaceWeightExtension p π α β (nil π.ker) →
    ∃ (σ : E) (u : ℤ_[p]), (∀ j : ℕ, 0 < j → u ^ j ≠ 1) ∧ PreservesSubgroup (MulAut.conjNormal σ : MulAut π.ker) N0 ∧
      ∀ N : OpenSubgroup π.ker, ClosedGroupLevels.HasFiniteProcyclicOrbit π (N : Subgroup π.ker) →
        SubgroupGraphEquivariance p (td0 p π (nil π.ker)) (MulAut.conjNormal : E →* MulAut π.ker) π.ker.subtype σ u N

end
end AbsoluteGrothendieck.LeglessGraphSystems
