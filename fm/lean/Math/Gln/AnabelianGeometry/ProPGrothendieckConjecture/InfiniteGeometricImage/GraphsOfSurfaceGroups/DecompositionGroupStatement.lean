import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.MultiplierStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions

namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open NumberField AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup
open scoped Pointwise
def DecompositionGroupOuterAction : Prop := ForallSurfaceGroups fun p _ Y => ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] [IsAlgClosure k K] (w : Ideal (𝓞 K)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  (κ : E →* MulAut Y.Q) (π : E →* K ≃ₐ[k] K), w.IsMaximal → (p : 𝓞 K) ∉ w → (Continuous fun z : E × Y.Q => κ z.1 z.2) → Continuous π → π.range = MulAction.stabilizer _ w → π.ker.map κ ≤ In Y →
  (In Y).relIndex (((w.inertia _).comap π).map κ) = 0 → ∃ (n : ℕ) (G : CuspidalGraphOfGroups Y.Q n 0) (V : OpenSubgroup E), 0 < n ∧ G.Good p (nl _) Y.g ∧ ∀ e ∈ V, HasMultiplier₂ (κ e) (MeasureValuedCocycles.cy p k K (π e)) ∧ (∀ i, ConjCyc (G.c i) (κ e (G.c i))) ∧
    (π e ∈ w.inertia _ → ∀ v, ∃ f, ∀ d ∈ G.D v, κ e d = f * d * f⁻¹)
end ProPGrothendieck.SO.SurfaceGraphMultiplier
