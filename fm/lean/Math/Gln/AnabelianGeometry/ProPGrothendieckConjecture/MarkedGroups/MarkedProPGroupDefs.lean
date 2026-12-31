import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightOneDefs

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Matrix ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp)
def MarkedProPCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K], p ≠ 2 → ForallProfiniteExtension K fun _ Q _ _ _ _ _ _ _ _ _ R j π => ∀ g n (a b : Fin g → Q) (x : Fin (n + 1) → Q),
  MarkSys p a b x → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (In x) j π ↔ (∀ e c, e * j (x c) * e⁻¹ ∈ j '' Cusp x) ∧ WeightsZeroOneWithOneOccurring p j π R ∧ NoFiniteOrbitOffMarks x j)
def ExponentCyclotomicOnInertia : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (κ : E →* MulAut M.Q) (r : E →* padicAbsGaloisGroup p)
  (η : E → ℤ_[p]ˣ), (Continuous fun z : E × M.Q => κ z.1 z.2) → Continuous r → IsOpen (r.range : Set (padicAbsGaloisGroup p)) → (∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (η e) τ) → HasWeightsZeroOneAlong p (κ ·) r Set.univ → W1 p κ r Set.univ →
  ∀ᶠ e in 𝓝 1, r e ∈ padicInertiaSubgroup p → η e = padicCyclotomicChar (r e)
def SelfDualExtensionOnInertia : Prop := ∀ (p : ℕ) [Fact p.Prime] (E ι ι' I : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (r : E →* padicAbsGaloisGroup p)
  (ρ : E →* Matrix ι ι ℚ_[p]) (ρ' : E →* Matrix ι' ι' ℚ_[p]) (A : I → Matrix ι' ι ℚ_[p]) (J : Matrix ι ι ℚ_[p]), p ≠ 2 → Continuous r → IsOpen (r.range : Set (padicAbsGaloisGroup p)) → Continuous ρ → Continuous ρ' →
  (∀ e, r e = 1 → ρ e = 1 ∧ ρ' e = 1) → (∀ k e, A k * ρ e = ρ' e * A k) → (∀ v, (∀ k, A k *ᵥ v = 0) → ∀ e, ρ e *ᵥ v = v) → J.det ≠ 0 →
  (∀ e, r e ∈ padicInertiaSubgroup p → ((padicCyclotomicChar (r e) : ℤ_[p]) : ℚ_[p]) • ((ρ e)ᵀ * J * ρ e) = J) → HasHodgeTateWeightsZeroOne₂ r ρ' → HasHodgeTateWeightsZeroOne₂ r ρ
def WeightsOfDoubleAnyExponent : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p) (Z : Ac M.Y) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] j κ (m : E →* Z.E) η A,
  M.IsDoubleOfExtension j κ η Z.j Z.κ m → Z.Lo A → (∀ e, Z.H2 (m e) ↔ η e = padicCyclotomicChar (Z.pr (m e))) ∧ (Z.HasWeightsZeroOne₂ A → HasWeightsZeroOneAlong p (κ ·) (Z.pr ∘ m) (m ⁻¹' A)) ∧
    ((∀ᶠ e in 𝓝 1, m e ∈ A → Z.pr (m e) ∈ padicInertiaSubgroup p → η e = padicCyclotomicChar (Z.pr (m e))) → (Z.HoldsNearOne A fun z => Z.pr z ∈ padicInertiaSubgroup p → Z.H2 z) ∧ (HasWeightsZeroOneAlong p (κ ·) (Z.pr ∘ m) (m ⁻¹' A) → Z.HasWeightsZeroOne₂ A))
def MarkedProPFibreCriterion : Prop := ForallUnramifiedExtension fun p _ _ _ W Q _ _ _ _ _ _ j π κ r => ∀ g n (a b : Fin g → Q) (y : Fin (n + 1) → Q), ProP p Q → MarkSys p a b y → (∀ e c, κ e (y c) ∈ Cusp y) →
  (∃ x, HasWeightsZeroOneAlong p (κ ·) r (DecompositionPreimage W π x) ∧ W1 p κ r (DecompositionPreimage W π x)) → NoFiniteOrbitOffMarks y j → ∃ x, ActsAsOnCurve p κ r (DecompositionPreimage W π x) {p} (In y)
def MarkedProPImplications : Prop := (SelfDualExtensionOnInertia → WeightsOfDoubleAnyExponent) ∧ (ExponentCyclotomicOnInertia → WeightsOfDoubleAnyExponent → H1 → S0 → MarkedProPFibreCriterion) ∧ (BaseNormalForm → MarkedProPFibreCriterion → LocalConverseWeights → ClosedFibresAreCurves → MarkedProPCriterion)
end ProPGrothendieck.MarkedSurfaceGroups
