import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MultiplicityOne.TraceMatchingStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MultiplicityOne.PositiveMeasureMultiplicityOne

noncomputable section
namespace ProPGrothendieck.MultiplicityOne₅
open Filter Topology MeasureTheory ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.HyperbolicCurves.PrymTorelli
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
def HasMultiplierOfInfiniteOrder {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (k : MulAut Y.Q) : Prop := ∃ u : ℤ_[p]ˣ, ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) k u ∧ ¬ IsOfFinOrder u
def ForAllContinuousActions (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (G : Type) [Group G] [TopologicalSpace G], (G →* MulAut Y.Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (G : Type) [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] (β : G →* MulAut Y.Q), (Continuous fun z : G × Y.Q => β z.1 z.2) → T p Y G β
def OneConjugationMatchesTracesOnCoset : Prop := ForAllContinuousActions fun p _ Y G _ _ β => ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (α : G →* MulAut Y.Q) (T : Set G), (Continuous fun z : G × Y.Q => α z.1 z.2) → (∀ N : OpenSubgroup Y.Q, ∃ O ≤ N, HyperbolicCurves.SubgroupLayerCondition O.toSubgroup) →
  (∀ q, ∃ y, α y = 1 ∧ β y = MulAut.conj q) → T ⊆ closure {x | ∃ (θ : MulAut Y.Q) (q : Y.Q), Continuous θ ∧ θ * α x * θ⁻¹ = MulAut.conj q * β x} → μ T ≠ 0 →
  ∃ x ∈ T, ∃ (θ : MulAut Y.Q) (y : G) (q : Y.Q), Continuous θ ∧ α y = 1 ∧ β y = MulAut.conj q ∧ θ * α x * θ⁻¹ = β (y * x) ∧ ∀ O : OpenSubgroup Y.Q, HyperbolicCurves.SubgroupLayerCondition O.toSubgroup → ∀ ψ : CharacterDisc p O.toSubgroup, HyperbolicCurves.Tr ψ → ∀ m : ℤ, ∀ᶠ h in 𝓝 1,
    ∀ n n' : MulAut O.toSubgroup, (∀ u, (n u : Y.Q) = (θ * α ((h * (y * x)) ^ m) * θ⁻¹) u) → (∀ u, (n' u : Y.Q) = β ((h * (y * x)) ^ m) u) → ψ.1 = ψ.1 ∘ n' → traceOnCocycles ψ n = traceOnCocycles ψ n'
def AlmostEveryMultiplierHasInfiniteOrder : Prop := ForAllContinuousActions fun p _ Y G _ _ β => ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure], (∃ᶠ x in 𝓝 1, ¬ ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (β x) 1) → μ {x | ¬ HasMultiplierOfInfiniteOrder (β x)} = 0 ∧ ∀ x (k : MulAut Y.Q), Continuous k →
  (∃ n ≠ (0 : ℕ), ∃ q, k ^ n = MulAut.conj q) → HasMultiplierOfInfiniteOrder (β x) → HasMultiplierOfInfiniteOrder (k * β x)
def FormDependentShiftIsUniform : Prop := ForAllContinuousActions fun p _ Y G _ _ β => ∀ (e : G) (I : Type) [Finite I] (K : I → Set (Y.Q × Y.Q)) (δ : I → MulAut Y.Q) (F : Finset Y.Q) (L : Set (Y.Q →* Multiplicative ℤ_[p])), L = {l : Y.Q →* _ | Continuous l} → 3 ≤ Y.g → HasMultiplierOfInfiniteOrder (β e) → (∀ i, Continuous (δ i)) →
  (∀ a ∈ F, ∃ l ∈ L, l a ≠ 1) → (∀ i, ∀ l ∈ L, (∀ k ∈ K i, l k.2 = 1) → l = 1) → (∀ l ∈ L, (∀ a ∈ F, l a ≠ 1) → ∃ i, ∃ c ∈ closure (Subgroup.zpowers e : Set G), ∀ k ∈ K i, l (k.1 * δ i (β c k.2)) = 1) →
  ∃ i, ∃ c ∈ closure (Subgroup.zpowers e : Set G), ∀ l ∈ L, ∀ k ∈ K i, l (k.1 * δ i (β c k.2)) = 1
end ProPGrothendieck.MultiplicityOne₅
