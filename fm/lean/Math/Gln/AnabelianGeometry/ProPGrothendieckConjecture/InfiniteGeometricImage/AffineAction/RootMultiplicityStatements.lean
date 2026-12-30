import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.SaturatedLogarithmStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.MeasureStatements

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.U (PreservesSubgroupFamily PowerHasSingleRoot FrattiniTowerStep FrattiniTowerIntersection Kb)
open ProPGrothendieck.SO.F (HasGeneralizedWeight lm)
open Subgroup (zpowers)
section
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (X : Subgroup Y.Q → Subgroup Y.Q) (t s : MulAut Y.Q) (O : Subgroup Y.Q)
abbrev RelativeTowerStep (i : ℕ) : Subgroup O := (FrattiniTowerStep X O i).subgroupOf O
def NoNormalSubgroupFixesQuotients : Prop := ∀ N : Subgroup Y.Q, N.Normal → (∀ V : Subgroup Y.Q, V.Normal → IsOpen (V : Set Y.Q) → ∀ g ∈ N, ∀ y ∈ V, g * y * g⁻¹ * y⁻¹ ∈ X V) → N = ⊥
def IsDualityPairingFamily (I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]) : Prop := ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → (∀ l, IsZeroExtendedHom U l ↔ ∃ y ∈ U, I U y = l) ∧ (∀ y z, I U y z = -I U z y) ∧ (∀ k q, HasMultiplier₂ k q → C.IsOpenInvariant k U → ∀ y z, I U (k y) (k z) = q * I U y z) ∧
  (∀ O ≤ U, IsOpen (O : Set Y.Q) → ∀ y ∈ O, C.IsNormOfForm U O (I U y) (I O y)) ∧ ∀ h (a b : Fin h → U), IsProPSurfaceGroup p a b → ∃ e : ℤ_[p]ˣ, ∀ y z, I U y z = e * ∑ i, (I U y (a i) * I U z (b i) - I U y (b i) * I U z (a i))
def ImageRootWeightZeroSubgroup (U : Subgroup Y.Q) : Subgroup Y.Q := .closure {y ∈ U | ∀ l : Y.Q → ℂ_[p], lg t l = 0 → (∀ z, IsRootDifference (zpowers t) U z → l z = 0) → (∀ m, ∃ l', IsZeroExtendedHom U l' ∧ l = (lg s)^[m] l') → l y = 0}
def LongBlocksRootsSpan (L M : ℂ_[p]) (k : ℕ) : Prop := k ≠ 0 ∧ M = (k + 2) * L ∧ (∃ U, IsOpenCharacteristicSubgroup U ∧ ∃ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l ∧ lg t l ≠ 0) ∧ ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (lg t)^[k + 1] l = 0 ∧ HasGeneralizedWeight s L ((lg t)^[k] l) ∧
  ((∀ y, IsRootDifference (zpowers t) U y → (lg t)^[k] l y = 0) → (lg t)^[k] l = 0) ∧ ((lg t)^[k] l = 0 → ∃ l', IsZeroExtendedHom U l' ∧ lg t l = lg t (lg t l'))
def NoUniversalNorm : Prop := ∀ U ≤ O, IsOpen (U : Set Y.Q) → FrattiniTowerIntersection X O ≤ U → ∀ l : Y.Q → ℤ_[p], C.IsUniversalNormForm (FrattiniTowerIntersection X O) U l → l = 0
def TwoFormsKillEachFloor : Prop := IsOpen (O : Set Y.Q) ∧ IsOpenNormalChain p (RelativeTowerStep X O) ∧ ∀ i, ∃ l : Fin 2 → Y.Q → ℂ_[p], LinearIndependent ℂ_[p] l ∧ ∀ j, IsZeroExtendedHom (FrattiniTowerStep X O i) (l j) ∧ ∀ y ∈ X (FrattiniTowerStep X O i), l j y = 0
variable {X O} (L : ℂ_[p]) {σ : MulAut O} {k : ℕ} (Γ : FloorPairingModule p O (RelativeTowerStep X O) σ k) (u : MulAut Y.Q) (π : Y.Q → Γ.M)
def IsTowerTopHomology : Prop := (∃ n ≠ 0, ∃ g ∈ O, u = t ^ (n : ℕ) * MulAut.conj g) ∧ Kb O u (FrattiniTowerIntersection X O) ∧ (∀ i, ∃ N, IsUnipotentLogarithm (FrattiniTowerStep X O i) u N) ∧ (∃ m ≠ 0, (∀ y, (σ y).1 = (s ^ (m : ℕ)) y) ∧ lm p (zC p Γ.q) = m * L ∧ ∃ η ∈ FrattiniTowerIntersection X O, π η = Γ.η ∧
    ∃ υ : Multiplicative ℤ_[p] →* MulAut Y.Q, (Continuous fun z : _ × Y.Q => υ z.1 z.2) ∧ υ (.ofAdd 1) = u ∧ s ^ m * u = MulAut.conj η * υ (.ofAdd Γ.q.1) * s ^ m) ∧ AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (FrattiniTowerIntersection X O) π ∧ π '' FrattiniTowerIntersection X O = Set.univ ∧
  (∀ y : O, Γ.c y = π (y * (u y)⁻¹)) ∧ ∃ I, IsDualityPairingFamily I ∧ ∀ z : O, z.1 ∈ FrattiniTowerIntersection X O → π z + Γ.D (π z) = π (u z) ∧ Γ.S (π z) = π (σ z) ∧ ∀ y : O, Γ.ρ y (π z) = π (y * z * y⁻¹) ∧ (y.1 ∈ FrattiniTowerIntersection X O → ∀ i, Γ.I i (π y) (π z) = I (FrattiniTowerStep X O i) y z)
def FinitelyManyRootOrbits {r : ℕ} (a : Fin (r + 1) → FrattiniTowerIntersection X O) : Prop := ∀ i (l : Y.Q → ℂ_[p]), IsZeroExtendedHom (FrattiniTowerStep X O i) l → lg t l = 0 → (∀ y ∈ O, ∀ j j', l (y * a j * (u y)⁻¹) = l (a j')) → ∀ z, IsRootDifference (zpowers t) (FrattiniTowerStep X O i) z → l z = 0
end
def B0 : Prop := ForallAutomorphismPairWithLogs fun _ _ _ t s L M => ∀ k, Mx (zpowers t) k → ¬ LogWordsPairRootsToZero (zpowers t) k → LongBlocksRootsSpan t s L M k
def ForallLongBlocks (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p), (Subgroup Y.Q → Subgroup Y.Q) → (_ _ : MulAut Y.Q) → ℂ_[p] → ℕ → Prop) : Prop := ForallAutomorphismPairWithLogs fun p _ Y t s L M => ∀ k, LongBlocksRootsSpan t s L M k → T p Y (ImageRootWeightZeroSubgroup t s) t s L k
def RootTowerProperties : Prop := ForallLongBlocks fun _ _ _ X t s _ _ => SO.U.IsSubgroupTower X ∧ PreservesSubgroupFamily X t ∧ PreservesSubgroupFamily X s ∧ PowerHasSingleRoot X t ∧ NoNormalSubgroupFixesQuotients X
def SmallLayersTwoFormsKillFloors : Prop := ForallSurfaceGroups fun _ _ Y => ∀ X, SO.U.IsSubgroupTower X → NoNormalSubgroupFixesQuotients X → ∃ W : OpenSubgroup Y.Q, ∀ O ≤ W.toSubgroup, IsOpen (O : Set Y.Q) → TwoFormsKillEachFloor X O
def HS : Prop := ForallLongBlocks fun p _ Y X t _ _ _ => ∀ O, TwoFormsKillEachFloor X O → ∀ U ≤ O, IsOpen (U : Set Y.Q) → FrattiniTowerIntersection X O ≤ U → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ y ∈ FrattiniTowerIntersection X O, l y = 0) → lg t l = 0 ∧ ∀ z, IsRootDifference (zpowers t) U z → l z = 0
def W2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F] [MeasureValuedCocycles.Pf F] (s : MulAut F) (S : List ℂ_[p]), p ≠ 2 → AbsoluteGrothendieck.SecondMomentDistributions.ProP p F → AbsoluteGrothendieck.SecondMomentDistributions.IsFreeProP p (⊤ : Subgroup F) → C.IsFrattiniTrivial p s → 0 ∉ S →
  (∀ O, IsOpenCharacteristicSubgroup O → ∀ l : F → ℂ_[p], IsZeroExtendedHom O l → ∃ m, (fun l => S.foldr (fun β f => lg s f - β • f) l)^[m] l = 0) → ∀ l m : F → ℤ_[p], IsZeroExtendedHom ⊤ l → IsZeroExtendedHom ⊤ m → ∀ y z, l y * m z = l z * m y
def NoUniversalNormOfTwoForms : Prop := ForallLongBlocks fun _ _ _ X _ _ _ _ => ∀ O, TwoFormsKillEachFloor X O → NoUniversalNorm X O
def RelativeTowerConditionsStatement : Prop := ForallSurfaceGroups fun p _ Y => ∀ X (O : Subgroup Y.Q), SO.U.IsSubgroupTower X → TwoFormsKillEachFloor X O → NoUniversalNorm X O → H1 (p := p) (RelativeTowerStep X O)
def ExistsTowerHomologyModule : Prop := ForallLongBlocks fun p _ _ X t s L k => ∀ O, TwoFormsKillEachFloor X O → NoUniversalNorm X O → ∃ σ, NoFixedPointOfPowerLift (p := p) (RelativeTowerStep X O) σ ∧ ∃ (Γ : FloorPairingModule p O (RelativeTowerStep X O) σ k) (u π : _), IsTowerTopHomology t s L Γ u π
def ForallTowerHomologyModules (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) X (O : Subgroup Y.Q) σ k (Γ : FloorPairingModule p O (RelativeTowerStep X O) σ k), (_ _ : MulAut Y.Q) → (Y.Q → Γ.M) → Prop) : Prop :=
  ForallLongBlocks fun p _ Y X t s L k => ∀ O σ Γ u π, TwoFormsKillEachFloor X O → NoUniversalNorm X O → IsTowerTopHomology t s L Γ u π → T p Y X O σ k Γ t u π
def R2 : Prop := ForallSurfaceGroups fun _ _ Y => ∀ (u : MulAut Y.Q) (O V B : Subgroup Y.Q) N r (c : Fin r → V) i, IsOpen (V : Set Y.Q) → C.IsNormalIn O V → SO.U.IsSaturatedLatticePreimage V B → B ≠ V → O ≤ Subgroup.normalizer (B : Set Y.Q) → Kb O u V → Kb V u B → IsUnipotentLogarithm V u N → SO.U.PrimePowerUnipotentOnLayers u →
  SO.U.HasRootsOnCharacters V u B c → V.relIndex O ≤ Nat.card {j // ∃ y ∈ O, c j * (y * (c i : Y.Q)⁻¹ * (u y)⁻¹) ∈ B}
def RootOrbitsPermuted : Prop := ForallTowerHomologyModules fun _ _ _ X O _ _ Γ t u π => ∃ (r : ℕ) (a : Fin (r + 1) → FrattiniTowerIntersection X O), FinitelyManyRootOrbits t u a ∧ ∀ j, ∃ j' y, Γ.PowerKillsAffineDifference (π (a j)) (Γ.st y (π (a j')))
def LA : Prop := ForallTowerHomologyModules fun _ _ _ X O _ _ Γ t u π => ∀ r (a : Fin (r + 1) → FrattiniTowerIntersection X O), FinitelyManyRootOrbits t u a → (Γ.OrbitDifferencesDetectPairing fun j => π (a j)) ∧ Γ.StableSubmoduleDetectsPairing fun j => π (a j)
def J2 : Prop := ForallTowerHomologyModules fun _ _ _ X O _ _ Γ t u π => ∀ r (a : Fin (r + 1) → FrattiniTowerIntersection X O), FinitelyManyRootOrbits t u a → Γ.C2 fun j => π (a j)
def OfB : Prop := (AffineActionFrame → LogNilpotencyIndexExists → JordanBlockBottomWeights → RootsMapOntoRoots → NoPositiveBottomWithOneRoot → B0) ∧ (AffineActionFrame → RootsMapOntoRoots → FixingNormalSubgroupKillsImage → WeightCountingStatement → RootTowerProperties) ∧ (AffineActionFrame → RootsMapOntoRoots → RootTowerProperties → HS ∧ (R2 → RootOrbitsPermuted)) ∧ (AffineActionFrame → RootTowerProperties → (HS → W2 → NoUniversalNormOfTwoForms) ∧ ExistsTowerHomologyModule ∧ LA ∧ J2)
end ProPGrothendieck.SO.A.B
