import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.DecompositionGroupStatement

namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open NumberField Multiplicative
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open scoped Pointwise
def TameQuotientStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] [IsAlgClosure k K] (w : Ideal (𝓞 K)) (D : Subgroup (K ≃ₐ[k] K)) (A : Type) [Group A] [TopologicalSpace A] [MeasureValuedCocycles.Pf A] (ρ : D →* A),
  w.IsMaximal → (p : 𝓞 K) ∉ w → D ≤ MulAction.stabilizer _ w → IsClosed (D : Set (K ≃ₐ[k] K)) → D.relIndex (MulAction.stabilizer _ w) ≠ 0 → ProP p A → Continuous ρ → ∃ (s t : D) (N : ℕ), 1 < N ∧ (MeasureValuedCocycles.cy p k K s : ℤ_[p]) = N ∧
    t.1 ∈ w.inertia _ ∧ ρ (s * t * s⁻¹) = ρ t ^ N ∧ (∀ g : D, g.1 ∈ w.inertia _ → ρ g ∈ AbsoluteGrothendieck.ProcyclicUniformWeights.Cyc (ρ t)) ∧ Dense ((Subgroup.zpowers s ⊔ (w.inertia _).subgroupOf D :) : Set D)
def OuterOpenSubgroupProP : Prop := ForallSurfaceGroups fun p _ Y => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (κ : E →* MulAut Y.Q), (Continuous fun z : E × Y.Q => κ z.1 z.2) → ∃ (P : OpenSubgroup E) (A : Type) (_ : Group A)
  (_ : TopologicalSpace A) (_ : MeasureValuedCocycles.Pf A) (ρ : P →* A), ProP p A ∧ Continuous ρ ∧ (In Y).comap κ ≤ P ∧ (∀ e, ρ e = 1 ↔ κ e ∈ In Y) ∧ ∀ t ∈ P, ∃ τ : Multiplicative ℤ_[p] →* MulAut Y.Q, (Continuous fun z : _ × Y.Q => τ z.1 z.2) ∧ τ (ofAdd 1) = κ t
def OfL : Prop := MultiplierAndInnerOnVertexGroups → TameQuotientStatement → OuterOpenSubgroupProP → DecompositionGroupOuterAction
end ProPGrothendieck.SO.SurfaceGraphMultiplier
