import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TriangularFlatStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeometricOrbitsStatement

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers)
def LC : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k], p ≠ 2 → Cardinal.mk k ≤ Cardinal.continuum → MarkedSurfaceGroups.ForallProfiniteExtension k fun _ Q E _ _ _ _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (j.range ⊔ Subgroup.centralizer (j.range : Set E)).index = 0 → (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π ↔ IR.FiniteFixerKeepsOuterAction p j π a b ∧ SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j)
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (D : Subgroup Z.E) (χ : Z.E →* ℤ_[p]ˣ)
def IsOuterHomologyQuotient {n : ℕ} (μ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]) : Prop := Continuous μ ∧ ∃ (P : OpenNormalSubgroup Z.E) (f : Z.E → Fin n → ℚ_[p]), ContinuousOn f ↑(D ⊓ P.toSubgroup) ∧ Submodule.span ℚ_[p] (f '' ↑(D ⊓ P.toSubgroup)) = ⊤ ∧
  ∀ d ∈ D ⊓ P.toSubgroup, (∀ d' ∈ D ⊓ P.toSubgroup, f (d * d') = f d + f d') ∧ (∀ e, f (e * d * e⁻¹) = μ e *ᵥ f d) ∧ (Z.κ d ∈ In Y → f d = 0)
def IsCyclotomicWeightSubgroup : Prop := IsClosed (D : Set Z.E) ∧ D.Normal ∧ Z.j.range ≤ D ∧ D ≤ χ.ker ∧ Continuous χ ∧ (∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) ∧ HasMultiplier₂ (Z.κ e) (χ e)) ∧
  (∀ n (μ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]), IsOuterHomologyQuotient D μ → ((∀ᶠ e in 𝓝 1, μ e = 1) → n = 0) ∧ ((∀ᶠ e in 𝓝 1, IsNilpotent (μ e - ((χ e : ℤ_[p]) : ℚ_[p]) • 1)) → ∀ᶠ e in 𝓝 1, μ e = ((χ e : ℤ_[p]) : ℚ_[p]) • 1)) ∧
  ∀ (n : ℕ → ℕ) (μ : ∀ i, Z.E →* Matrix (Fin (n i)) (Fin (n i)) ℚ_[p]) (P : OpenSubgroup Z.E), (∀ i, IsOuterHomologyQuotient D (μ i) ∧ ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, IsNilpotent (μ i e - 1)) → ∃ (s : Z.E) (φ : ℂ_[p] →+ ℂ_[p]),
    φ (lm p (zC p (χ s))) = 1 ∧ ∀ i, ∀ z ∈ (lm p (bc (μ i s))).charpoly.roots, φ z = 0 ∨ φ z = 1
end
def ForallCyclotomicWeightData (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y), Subgroup Z.E → Set (MulAut Y.Q) → (Z.E →* ℤ_[p]ˣ) → Prop) : Prop := ForallSurfaceGroups fun p _ Y => ∀ (Z : Ac Y) D χ, IsCyclotomicWeightSubgroup D χ → IsVirtuallySolubleOnLayers Z.κ.range → IsInfiniteNodeFree (D.map Z.κ) → T p Y Z D (Z.κ '' D) χ
def CommutatorFlagStatement : Prop := ForallCyclotomicWeightData fun _ _ _ Z D S _ => LongLogWordsVanish S ∧ (∀ s, PowerKeptOnFlags (D.map Z.κ) (Z.κ s)) ∧ ∀ U, IsOpenCharacteristicSubgroup U → ∃ P : OpenNormalSubgroup Z.E, (∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, ∃ N, IsUnipotentLogarithm U (Z.κ e) N) ∧ ∀ s, IsNormalizedPowerSubgroup S (Z.κ s) U ((D ⊓ P.toSubgroup).map Z.κ)
def FirstWeightCondition : Prop := ForallCyclotomicWeightData fun p _ _ Z _ S χ => ∀ s, W1 S (Z.κ s) (lm p (zC p (χ s)))
def WeightsInZeroOneTwo : Prop := ForallCyclotomicWeightData fun p _ _ Z _ S χ => ∀ s, ¬ IsOfFinOrder (χ s) → OnlyWeightsMoveOnAllLayers S (Z.κ s) (lm p (zC p (χ s))) {0, 1, 2}
def WeightFunctionalExists : Prop := ForallCyclotomicWeightData fun p _ _ Z D S χ => ∀ U, IsOpenCharacteristicSubgroup U → ∃ (s : Z.E) (φ : ℂ_[p] →+ ℂ_[p]), φ (lm p (zC p (χ s))) = 1 ∧ ∃ D' ≤ D.map Z.κ, IsNormalizedPowerSubgroup S (Z.κ s) U D' ∧ Pos (Z.κ s) φ U D'
def WeightsEqualOne : Prop := ForallCyclotomicWeightData fun p _ _ Z _ S χ => ∀ s, ¬ IsOfFinOrder (χ s) → OnlyWeightsMoveOnAllLayers S (Z.κ s) (lm p (zC p (χ s))) {1}
def AutomorphismSetCondition : Prop := ForallCyclotomicWeightData fun _ _ _ _ _ S _ => ∀ k ∈ S, U.PowerHasSingleRoot (U.LogarithmCommonKernel S) k
def F1 : Prop := ForallCyclotomicWeightData fun p _ _ _ _ S _ => (∀ W, ¬ U.W2 S W) → ∃ x, ∀ k ∈ S, HoldsForPowersOnAllLayers p (.zpowers k) x
def NoCyclotomicWeightData : Prop := ForallCyclotomicWeightData fun _ _ _ _ _ _ _ => False
def WeightSubgroupForOpenImage (C : Cardinal → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (T : Set k), Cardinal.mk k ≤ Cardinal.continuum → IsTranscendenceBasis ℚ ((↑) : T → k) →
  MarkedSurfaceGroups.ForallProfiniteExtension k fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ (φ : Y.Q ≃ₜ* Q) (κ : E →* MulAut Y.Q), (∀ e q, j (φ (κ e q)) = e * j (φ q) * e⁻¹) → C (Algebra.trdeg k F) →
    IR.NearIdentityKeepsOuterAction p (IntermediateField.adjoin ℚ T).toSubfield j π (φ ∘ Y.a) (φ ∘ Y.b) → ∃ (Z : Ac Y) (D : Subgroup Z.E) (χ : _), IsCyclotomicWeightSubgroup D χ ∧ D.map Z.κ ≤ κ.range ∧ (D.map Z.κ).relIndex κ.range ≠ 0
def G1 : Prop := WeightSubgroupForOpenImage (· = 1)
def WeightSubgroupAnyDimension : Prop := WeightSubgroupForOpenImage (· ≠ 0)
def CyclotomicWeightImplications : Prop := CommutatorFlagStatement ∧ (CommutatorFlagStatement → WeightFunctionalExists ∧ (UnipotentSubgroupWeights → FirstWeightCondition ∧ (FirstWeightCondition → WeightsInZeroOneTwo)) ∧ (FirstWeightCondition → WeightsInZeroOneTwo → WeightFunctionalExists → F.T4 → WeightsEqualOne) ∧ (WeightsEqualOne → U.UnipotentRoots → F.T0 → F.RootDifferencesExtendToCocycles → AutomorphismSetCondition) ∧ (SO.LF → F.InnerOverFieldAtAllDepths → FirstWeightCondition → WeightsEqualOne → F.PositiveWeightTower → U.IsotropicTowerHasNode → F1) ∧ (F.InnerOverFieldAtAllDepths → F.NearIdentityNodeStatement → AutomorphismSetCondition → F1 → U.UF' → NoCyclotomicWeightData)) ∧
  (IR.SingleIrreducibleLayer.WeightedBaseCurveCase → IR.SingleIrreducibleLayer.RamifiedPlaceExists → G1) ∧ (G1 → WeightSubgroupAnyDimension) ∧ (VirtuallySolubleAction.FiniteOrbitOfAllLayers → VirtuallySolubleAction.IrreducibleLayersOfNotSoluble → VirtuallySolubleAction.SolubleNormalSubgroupFinite → NormalSubgroupNodeGivesNode → GeometricOrbitsComplexBase → IR.AlgClosedBaseCase → WeightSubgroupAnyDimension → NoCyclotomicWeightData → LC)
end ProPGrothendieck.SO.S
