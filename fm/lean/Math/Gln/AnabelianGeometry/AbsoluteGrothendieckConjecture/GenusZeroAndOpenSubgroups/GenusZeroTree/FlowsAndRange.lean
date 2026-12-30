import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.EdgeCount.VertexExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.EdgeCount.VanishingHomomorphisms

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OrthogonalTreeFlows
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def quotientFlowsEqHomValues : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    orthogonalProcyclicHypotheses p g a b c → ∀ (V : Type) [TopologicalSpace V] [CompactSpace V] [T2Space V]
    [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), isProfiniteTreeModP p c V o t →
    (∀ s, (∃ l ∈ locallyConstantHomsZMod p F, l (c s) ≠ 0) → ∀ f : locallyConstantModP p V,
      (∀ e, f (t e) - f (o e) = edgeOrbitIndicator p c s e) → ∃ (z : F) (v : V), f (z • v) ≠ f v) →
    ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (r : Ω → V), (∀ w, ∃ ω, ∃ x : F, x • r ω = w) →
    (∀ ω ω' (x : F), x • r ω = r ω' → ω = ω') → ∀ (o' t' : Fin k → Ω),
    (∀ s, ∃ x : F, x • r (o' s) = o (baseEdge c s)) → (∀ s, ∃ x : F, x • r (t' s) = t (baseEdge c s)) →
    ∃ u : Fin k → ZMod p, (∀ s, u s ≠ 0) ∧
      ∀ z : Fin k → ZMod p, Flow p o' t' z ↔ ∃ l ∈ locallyConstantHomsZMod p F, ∀ s, z s = u s * l (c s)

def crossingZeroOfVertexHomDifference : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    orthogonalProcyclicHypotheses p g a b c → ∀ (V : Type) [TopologicalSpace V] [CompactSpace V] [T2Space V]
    [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), isProfiniteTreeModP p c V o t →
    ∀ (Ω : Type) (r : Ω → V), (∀ w, ∃ ω, ∃ x : F, x • r ω = w) →
    (∀ ω ω' (x : F), x • r ω = r ω' → ω = ω') → ∀ (ωs : Fin k × Bool → Ω) (xs : Fin k × Bool → F),
    (∀ q, xs q • r (ωs q) = baseEdgeEndpoint c o t q) → ∀ s : Fin k,
    (∃ h : Ω → F → ZMod p, (∀ ω, isLocallyConstantHomZMod p (MulAction.stabilizer F (r ω)) (h ω)) ∧
      ∀ i, h (ωs (i, true)) ((xs (i, true))⁻¹ * c i * xs (i, true)) -
        h (ωs (i, false)) ((xs (i, false))⁻¹ * c i * xs (i, false)) = if i = s then 1 else 0) →
    ∀ f : locallyConstantModP p V, (∀ e, f (t e) - f (o e) = edgeOrbitIndicator p c s e) → ∀ (z : F) (v : V), f (z • v) = f v
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OrthogonalTreeFlows
