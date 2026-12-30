import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.UnramifiedExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.TwoLevelNodes

namespace ProPGrothendieck.SO.W
open MulAut
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
abbrev Fr := ∀ (Q E : Type) [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E], (Q →* E) → (E →* MulAut Q) → Subgroup E → Prop
variable (𝒜 : Fr)
def ForallFramesInClass (T : ∀ (p : ℕ) [Fact p.Prime] (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E], (Q →* E) → (E →* MulAut Q) → Subgroup E → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] j κ Γ, p ≠ 2 → 𝒜 Q E j κ Γ → T p Q E j κ Γ
def K0 : Prop := ForallFramesInClass 𝒜 fun _ _ _ E _ _ _ _ _ j κ Γ => Continuous j ∧ Function.Injective j ∧ (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧ Γ.Normal ∧ IsClosed (Γ : Set E) ∧
  ∃ (X : Type) (_ : Group X) (_ : TopologicalSpace X) (_ : IsTopologicalGroup X) (_ : T2Space X) (_ : TotallyDisconnectedSpace X) (π : E →* X), Continuous π ∧ π.ker ⊓ Γ = j.range
def LevelMultipliersFinite : Prop := ForallFramesInClass 𝒜 fun p _ _ E _ _ _ _ _ j κ Γ => ∀ v : E →* ℤ_[p]ˣ, Continuous v → j.range ⊔ κ.ker ≤ v.ker → ∀ e ∈ Γ, IsOfFinOrder (v e)
def FrameOfLevel : Prop := ForallFramesInClass 𝒜 fun p _ _ E _ _ _ _ _ _ κ Γ => ∀ P 𝓘, p ∈ P → IR.IsHyperbolicCurveGroup p P 𝓘 → TowerLevels₃.IsStableUnderAction κ (⋃₀ 𝓘) → ∀ (l : ProPLevel p (⋃₀ 𝓘)) (α : E →* MulAut l.Y.Q), IsOpenCharacteristicSubgroup l.O.toSubgroup → (∀ e c, l.In (κ e) c ↔ c = α e) → HasInfiniteOuterImage α Γ →
  ∃ (R : OpenSubgroup E) (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G) (m : R.toSubgroup →* G) (j1 : l.Y.Q →* G) (κ1 : G →* MulAut l.Y.Q) (Γ1 : Subgroup G),
    IsOpenQuotientMap m ∧ 𝒜 _ _ j1 κ1 Γ1 ∧ HasInfiniteOuterImage κ1 Γ1 ∧ (∀ e, κ1 (m e) = α e) ∧ Γ1 = (Γ.subgroupOf R.toSubgroup).map m
def FrameCriterion : Prop := ForallSurfaceGroups fun p _ Y => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (j : Y.Q →* E) κ Γ, 𝒜 _ _ j κ Γ → HasInfiniteOuterImage κ Γ → SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j →
  (∃ e u, HasMultiplier₂ (κ e) u ∧ ¬ IsOfFinOrder u) ∧ ∀ f : Y.Q →* Multiplicative ℤ_[p], Continuous f → (∀ᶠ e in nhds 1, ∀ y, f (κ e y) = f y) → f = 1
def AE' (Q : Type) [Group Q] [TopologicalSpace Q] (T : ∀ (E : Type) [Group E] [TopologicalSpace E], (Q →* E) → (E →* MulAut Q) → Subgroup E → Prop) : Prop :=
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] j κ Γ, 𝒜 Q E j κ Γ → T E j κ Γ
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights MarkedSurfaceGroups in
def VF' : Prop := SurfaceGraphMultiplier.ForallMarkedGraphs fun p _ F _ _ _ _ _ G => AE' 𝒜 F fun E _ _ j κ Γ => ∀ u : E →* ℤ_[p]ˣ, Continuous u → (∀ᶠ e in nhds 1, SurfaceGraphMultiplier.KeepsFlagsWithExponent (κ e) (u e) G) → (∀ e, κ e ∈ (conj : F →* _).range → u e = 1) → ∀ v, ∃ (M : MarkedGroupWithDouble p) (ι : M.Q →* F) (N : Subgroup E) (j' : M.Q →* N) (κ' : N →* MulAut M.Q),
  Continuous ι ∧ Function.Injective ι ∧ ι.range = G.D v ∧ M.g = G.gv v ∧ M.n + 1 = G.nv v ∧ IsClosed (N : Set E) ∧ 𝒜 _ _ j' κ' (Γ.subgroupOf N) ∧ (∀ e y, κ e.1 (ι y) = ι (κ' e y)) ∧ (∀ e, ∃ τ, M.RaisesMarksToPower (κ' e) (u e) τ) ∧
    (∀ᶠ e in nhds 1, ∃ q, j q * e ∈ N) ∧ ∀ y ≠ 1, ∀ e f, f * ι y * f⁻¹ ∈ Cyc (G.c e) → y ∈ Cusp M.x
def TV' : Prop := SurfaceGraphMultiplier.ForallMarkedGraphs fun p _ F _ _ _ _ _ G => AE' 𝒜 F fun _ _ _ _ κ Γ => (∀ᶠ e in nhds 1, SurfaceGraphMultiplier.KeepsFlagsWithExponent (κ e) (1 : ℤ_[p]ˣ) G ∧ (e ∈ Γ → ∀ v, ∃ f, ∀ d ∈ G.D v, κ e d = f * d * f⁻¹)) → ¬ HasInfiniteOuterImage κ Γ
def AM' (T : ∀ (p : ℕ) [Fact p.Prime] (M : MarkedSurfaceGroups.MarkedGroupWithDouble p) (E : Type) [Group E] [TopologicalSpace E], (E →* MulAut M.Q) → (E →* ℤ_[p]ˣ) → Prop) : Prop :=
  M.ForallMarkedCurves fun p _ M => AE' 𝒜 M.Q fun E _ _ _ κ Γ => ∀ u : E →* ℤ_[p]ˣ, Continuous u → (∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (u e) τ) → HasInfiniteOuterImage κ Γ → T p M E κ u
def SN' : Prop := AM' 𝒜 fun p _ M _ _ _ κ u => (∃ G : AbsoluteGrothendieck.MarkedGraphOfGroups.CuspidalGraphOfGroups M.Q 1 (M.n + 1), G.Good p M.x M.g ∧ G.Rig ∧ G.c 0 ∉ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.Cusp M.x ∧ ∀ᶠ e in nhds 1, SurfaceGraphMultiplier.KeepsFlagsWithExponent (κ e) (u e) G) ∨
  (∃ e, ¬ IsOfFinOrder (u e)) ∧ ∀ (O : Subgroup M.Q) (f : M.Q → ℤ_[p]), IsOpen (O : Set M.Q) → SurfaceGroupOuterActions.C.IsZeroExtendedHom O f → (∀ᶠ e in nhds 1, f ∘ κ e = f) → f = 0
def MM' : Prop := AM' 𝒜 fun _ _ _ _ _ _ _ u => ∃ e, ¬ IsOfFinOrder (u e)
def MU' : Prop := SurfaceGraphMultiplier.ForallMarkedGraphs fun p _ F _ _ _ _ _ G => AE' 𝒜 F fun E _ _ _ κ Γ => ∀ u : E →* ℤ_[p]ˣ, Continuous u → (∀ᶠ e in nhds 1, SurfaceGraphMultiplier.KeepsFlagsWithExponent (κ e) (u e) G) → (∀ e, κ e ∈ (conj : F →* _).range → u e = 1) → HasInfiniteOuterImage κ Γ → ∃ e, ¬ IsOfFinOrder (u e)
def FrameNodesOnTwoLevels : Prop := ForallFramesInClass 𝒜 fun p _ Q _ _ _ _ _ _ j _ Γ => ∀ P, p ∈ P → IR.IsHyperbolicCurveGroup (Q := Q) p P {{1}} → ∀ l₀ l : UnmarkedLevel p Q, l.O ≤ l₀.O → IsInfiniteOnLevel j Γ l₀ → IsInfiniteOnLevel j Γ l → ¬ M.NoFiniteCyclicOrbitOnLevel j l₀ → ¬ M.NoFiniteCyclicOrbitOnLevel j l → HasStableGraphOnLevels j l₀ l
end ProPGrothendieck.SO.W

namespace ProPGrothendieck.SO.W
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
def DeepFamiliesGiveCut : Prop := M.ForallMarkedCurves fun p _ M => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (κ : E →* MulAut M.Q) (u : E →* ℤ_[p]ˣ), (Continuous fun z : E × M.Q => κ z.1 z.2) → Continuous u → MulAut.conj.range ≤ κ.range →
  (∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (u e) τ) → (∀ N : OpenNormalSubgroup M.Q, ∃ l : SO.M.MarkedLevel M, l.O ≤ N ∧ MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup ∧ ∃ S, SO.M.IsInvariantOrthogonalFamily κ.range l S) →
    ∃ G : CuspidalGraphOfGroups M.Q 1 (M.n + 1), G.Good p M.x M.g ∧ G.Rig ∧ G.c 0 ∉ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.Cusp M.x ∧ ∀ᶠ e in nhds 1, SurfaceGraphMultiplier.KeepsFlagsWithExponent (κ e) (u e) G
end ProPGrothendieck.SO.W
