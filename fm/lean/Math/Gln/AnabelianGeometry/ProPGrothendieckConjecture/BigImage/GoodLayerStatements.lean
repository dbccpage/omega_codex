import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.TracePreservingMapsStatements

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Filter Topology MeasureTheory ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves
def HasGoodDeepLayers (p : ℕ) [Fact p.Prime] {Q G : Type} [Group Q] [TopologicalSpace Q] [Group G] [TopologicalSpace G] (β : G →* MulAut Q) : Prop := ∃ U : OpenSubgroup Q, ∀ V ≤ U, HyperbolicCurves.SubgroupLayerCondition V.toSubgroup → 6 ≤ V.toSubgroup.index ∧
  ∀ b : G →* MulAut V.toSubgroup, (∀ g y, (b g y : Q) = β g y) → BigImageAtGeneralCharacters p b ∧ NoLineKeepsTraces p b ∧ ∀ g (x y : Fin g → V.toSubgroup), IsProPSurfaceGroup p x y → ∃ᶠ e in 𝓝 1, ¬ AbsoluteGrothendieck.NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp x) (tp y) (b e) 1
def ForAllActionsWithGoodLayers (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (G : Type) [Group G] [TopologicalSpace G], (G →* MulAut Y.Q) → Prop) : Prop := MultiplicityOne₅.ForAllContinuousActions fun p _ Y G _ _ β => HasGoodDeepLayers p β → T p Y G β
def CurveForEachSurfaceGroup : Prop := ∀ T : ∀ (p : ℕ) [Fact p.Prime], ClosedProPSurfaceGroup p → Prop, (CurveTowers.ForAllGeometricGroupMaps fun p _ _ _ _ Y _ _ => T p Y) → ∀ (p : ℕ) [Fact p.Prime] Y, T p Y
def InnerOfFiniteOrderOnLayers : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), ∃ N : OpenSubgroup Y.Q, ∀ φ : MulAut Y.Q, (∀ y, y⁻¹ * φ y ∈ N) → (∀ O : OpenSubgroup Y.Q, HyperbolicCurves.SubgroupLayerCondition O.toSubgroup → ∃ n ≠ (0 : ℕ), IsTrivialOnHoms p O.toSubgroup (φ ^ n)) → Continuous φ → ∃ d, φ = MulAut.conj d
def InnerOfCentralizingActionNearOne : Prop := ForAllActionsWithGoodLayers fun p _ Y _ _ _ β => ∃ N : OpenSubgroup Y.Q, HyperbolicCurves.SubgroupLayerCondition N.toSubgroup ∧ ∀ φ : MulAut Y.Q, Continuous φ → (∀ y, y⁻¹ * φ y ∈ N) →
  ((∀ O : OpenSubgroup Y.Q, HyperbolicCurves.SubgroupLayerCondition O.toSubgroup → ∀ᶠ w in 𝓝 1, IsTrivialOnHoms p O.toSubgroup (φ⁻¹ * β w * φ * (β w)⁻¹)) ∨ ∀ᶠ w in 𝓝 1, ∃ q, φ⁻¹ * β w * φ * (β w)⁻¹ = MulAut.conj q) → ∃ d, φ = MulAut.conj d
def ConjugateNearOneOfPositiveMeasure : Prop := ForAllActionsWithGoodLayers fun _ _ Y G _ _ β => ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (α : G →* MulAut Y.Q) (T : Set G), (Continuous fun z : G × Y.Q => α z.1 z.2) → (∀ q, ∃ y, α y = 1 ∧ β y = MulAut.conj q) →
  T ⊆ closure {x | ∃ (θ : MulAut Y.Q) (q : Y.Q), Continuous θ ∧ θ * α x * θ⁻¹ = MulAut.conj q * β x} → μ T ≠ 0 → ∃ x ∈ T, ∃ θ : MulAut Y.Q, Continuous θ ∧ ∀ᶠ y in pure x ⊔ 𝓝 1, ∃ q, θ * α y * θ⁻¹ * β y⁻¹ = MulAut.conj q
end ProPGrothendieck.BigImage₂
