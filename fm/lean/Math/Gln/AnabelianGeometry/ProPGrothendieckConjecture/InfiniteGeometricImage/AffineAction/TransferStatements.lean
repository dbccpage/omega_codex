import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.SaturatedLogarithmStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.MeanStatements

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.U (PreservesSubgroupFamily PowerHasSingleRoot LogarithmCommonKernel FrattiniTowerIntersection FrattiniTowerStep)
open AbsoluteGrothendieck.SurfaceGroupFreeCover (Fam Fix)
def VirtuallyFreeTransfers : Prop := V.ForallOpenNormalSubgroups fun p _ B _ _ _ => ∀ (V : Subgroup B) [V.FiniteIndex] (t : V →* Multiplicative ℤ_[p]) m, V.Normal → IsOpen (V : Set B) → Continuous t →
  (∀ N ≥ V, ∀ [N.FiniteIndex] (c : N →* Multiplicative ℤ_[p]), V.relIndex N < p ^ m → Continuous c → ∀ y, (p : ℤ_[p]) ∣ (c.transfer y).toAdd) → ∀ y, (p : ℤ_[p]) ^ m ∣ (t.transfer y).toAdd
section
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (X : Subgroup Y.Q → Subgroup Y.Q) (D : Subgroup (MulAut Y.Q)) (k : ℕ) (U N : Subgroup Y.Q)
def FixedFamiliesExtend {Φ : Type} [Group Φ] [TopologicalSpace Φ] (φ : Φ →* Y.Q) : Prop := ∀ β : ℕ → Φ → ℤ_[p], Fam ((FrattiniTowerIntersection X U).comap φ) (fun i => (FrattiniTowerStep X U i).comap φ) β → Fix ((FrattiniTowerIntersection X U).comap φ) (fun i => (FrattiniTowerStep X U i).comap φ) β →
  ∀ i, AbsoluteGrothendieck.SurfaceGroupFreeCover.Ext ((FrattiniTowerIntersection X U).comap φ) ((FrattiniTowerStep X U i).comap φ) (β i)
def ProPImageTransferCondition : Prop := ∀ (Φ : Type) [Group Φ] [TopologicalSpace Φ] [MeasureValuedCocycles.Pf Φ] (φ : Φ →* Y.Q), AbsoluteGrothendieck.SecondMomentDistributions.ProP p Φ → AbsoluteGrothendieck.SecondMomentDistributions.IsFreeProP p (⊤ : Subgroup Φ) → Continuous φ → φ.range = U → FixedFamiliesExtend X U φ
def UniversalNormSpan : Submodule ℂ_[p] (Y.Q → ℂ_[p]) := .span _ {f | ∃ l, IsZeroExtendedHom U l ∧ C.IsUniversalNormForm (FrattiniTowerIntersection X U) U l ∧ f = zC p ∘ l}
def LongestWordImages : Submodule ℂ_[p] (Y.Q → ℂ_[p]) := .span _ {f | ∃ (w : List D) (l : _), w.length = k ∧ IsZeroExtendedHom U l ∧ f = w.foldr (lg ·.1) l}
def RootDualWordSpan : Submodule ℂ_[p] (Y.Q → ℂ_[p]) := .span _ {f | ∃ (w : List D) (l y : _), w.length = k ∧ IsRootDifference D U y ∧ IsPairingWith U y l ∧ f = w.foldr (lg ·.1) l}
def SaturatedRootWordKernelSum : Subgroup Y.Q := .closure {y ∈ U | ∀ f ∈ LongestWordImages D k U, (∀ z, IsRootDifference D U z → f z = 0) → f y = 0}
def IsEquivariantRootTower : Prop := SO.U.IsSubgroupTower X ∧ ∀ t ∈ D, PreservesSubgroupFamily X t ∧ PowerHasSingleRoot X t
def LogKernelNontrivialModP : Prop := N ≤ U ∧ ∃ y ∈ LogarithmCommonKernel (D : Set _) N, ∃ f : Y.Q → ZMod p, IsZeroExtendedHom U f ∧ f y ≠ 0
def IsLevelBelow (n : ℕ) : Prop := ∀ y, y ∈ N ↔ y ∈ U ∧ ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom U l → (p : ℤ_[p]) ^ n ∣ l y
def HasSlowNormGrowth (F : Subgroup Y.Q → Submodule ℂ_[p] (Y.Q → ℂ_[p])) : Prop := ∀ W ≤ U, IsOpenCharacteristicSubgroup W → ∃ c, ∀ n V, IsLevelBelow W V n → ∃ (l l' : Y.Q → ℤ_[p]) (y : _), zC p ∘ l' ∈ F V ∧ C.IsNormOfForm U V l l' ∧ ¬ (p : ℤ_[p]) ^ (k * n + c) ∣ l y
end
def ForallUnipotentMultiplierOne (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p), Subgroup (MulAut Y.Q) → Prop) : Prop := ForallSurfaceGroups fun p _ Y => ∀ D : Subgroup (MulAut Y.Q), (∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1) → IsVirtuallyUnipotentOnLayers D → T p Y D
def ForallMaximalWordLength (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p), Subgroup (MulAut Y.Q) → ℕ → Prop) : Prop := ForallUnipotentMultiplierOne fun p _ Y D => ∀ k ≠ 0, Mx D k → T p Y D k
def BoundedRankOnLayersAbelian : Prop := ForallSurfaceGroups fun p _ Y => ∀ (E : Subgroup Y.Q) j, IsClosed (E : Set Y.Q) → ∀ a ∈ E, ∀ b ∈ E, Commute a b ∨ ∃ W, IsOpenCharacteristicSubgroup W ∧ ∃ (l : Fin j → Y.Q → ℤ_[p]) (x : Fin j → Y.Q), (∀ i, IsZeroExtendedHom W (l i) ∧ x i ∈ E ⊓ W) ∧ (Matrix.of fun a b => l a (x b)).det ≠ 0
def LayerIndexLimits : Prop := ForallUnipotentMultiplierOne fun p _ _ D => ∀ U j, IsOpenCharacteristicSubgroup U → (∀ W ≤ U, IsOpenCharacteristicSubgroup W → ∃ c, ∀ n V, IsLevelBelow W V n → ∃ N ≥ V, V.relIndex N ≤ p ^ (j * n + c) ∧ LogKernelNontrivialModP D U N) → ∃ x, ∀ t ∈ D, HoldsForPowersOnAllLayers p (.zpowers t) x
def NestedLayerNormStatement : Prop := ForallUnipotentMultiplierOne fun p _ Y D => ∀ X U V O (l l' : Y.Q → ℤ_[p]) m y, IsEquivariantRootTower X D → IsOpenCharacteristicSubgroup U → IsOpenCharacteristicSubgroup V → IsOpenCharacteristicSubgroup O → O ≤ V → V ≤ U → C.IsNormOfForm U V l l' → Set.indicator O (zC p ∘ l') ∈ UniversalNormSpan X O → ¬ (p : ℤ_[p]) ^ m ∣ l y → ∃ N ≥ V, V.relIndex N ≤ p ^ m ∧ LogKernelNontrivialModP D U N
def LL : Prop := ForallSurfaceGroups fun _ _ Y => ∀ X (O : Subgroup Y.Q), SO.U.IsSubgroupTower X → IsOpen (O : Set Y.Q) → ProPImageTransferCondition X O → FixedFamiliesExtend X O O.subtype
def SaturatedKernelRootTower : Prop := ForallMaximalWordLength fun _ _ _ D k => IsEquivariantRootTower (SaturatedRootWordKernelSum D k) D
def LongestWordsRestrictToLayer : Prop := ForallMaximalWordLength fun _ _ Y D k => ∀ V O : Subgroup Y.Q, IsOpen (V : Set Y.Q) → IsOpenCharacteristicSubgroup O → O ≤ V → (∀ f ∈ LongestWordImages D k V, Set.indicator O f ∈ LongestWordImages D k O ∧ ((RootDualWordSpan D k V = ⊥) → ∀ y ∈ SaturatedRootWordKernelSum D k V, f y = 0)) ∧ ∀ f ∈ RootDualWordSpan D k V, Set.indicator O f ∈ RootDualWordSpan D k O
def L1' : Prop := ForallMaximalWordLength fun _ _ Y D k => ∀ X O, IsEquivariantRootTower X D → IsOpenCharacteristicSubgroup O → FixedFamiliesExtend X O O.subtype → (∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → ∀ f ∈ LongestWordImages D k V, ∀ y ∈ X V, f y = 0) → LongestWordImages D k O ≤ UniversalNormSpan X O
def L2 : Prop := ForallMaximalWordLength fun _ _ _ D k => LogWordsPairRootsToZero D k → ∀ O, IsOpenCharacteristicSubgroup O → RootDualWordSpan D k O ≤ UniversalNormSpan (SaturatedRootWordKernelSum D k) O
def WordImageGrowth : Prop := ForallMaximalWordLength fun _ _ _ D k => ∀ U, IsOpenCharacteristicSubgroup U → (LongestWordImages D k U ≠ ⊥ → HasSlowNormGrowth (k + 1) U (LongestWordImages D k)) ∧ (RootDualWordSpan D k U ≠ ⊥ → HasSlowNormGrowth (k + 1) U (RootDualWordSpan D k))
def NoFixedClassOnDeepTowers : Prop := ForallMaximalWordLength fun _ _ Y D k => ∀ X, IsEquivariantRootTower X D → (∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → ∀ f ∈ LongestWordImages D k V, ∀ y ∈ X V, f y = 0) → ∃ W, IsOpenCharacteristicSubgroup W ∧ ∀ O ≤ W, IsOpenCharacteristicSubgroup O → ProPImageTransferCondition X O
def OfE : Prop := (BoundedRankOnLayersAbelian → LayerIndexLimits) ∧ (VirtuallyFreeTransfers → NestedLayerNormStatement) ∧ (RootsMapOntoRoots → SaturatedKernelRootTower ∧ LongestWordsRestrictToLayer ∧ (SaturatedKernelRootTower → L2) ∧ WordImageGrowth) ∧ (NoFixedClassOnDeepTowers → LayerIndexLimits → NestedLayerNormStatement → LL → SaturatedKernelRootTower → LongestWordsRestrictToLayer → L1' → L2 → WordImageGrowth → CommonNodeExists)
end ProPGrothendieck.SO.A
