import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.EdgeCount

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def vertexGroupHomExtension : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k : ℕ) (c : Fin k → F) (V : Type) [TopologicalSpace V]
    [CompactSpace V] [T2Space V] [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V),
    isProfiniteTreeModP p c V o t → ∀ (Ω : Type) (r : Ω → V), (∀ w, ∃ ω, ∃ x : F, x • r ω = w) →
    (∀ ω ω' (x : F), x • r ω = r ω' → ω = ω') → ∀ h : Ω → F → ZMod p,
    (∀ ω, isLocallyConstantHomZMod p (MulAction.stabilizer F (r ω)) (h ω)) →
    (∀ i ω ω' (x x' : F), x • r ω = t (baseEdge c i) → x' • r ω' = o (baseEdge c i) →
      h ω (x⁻¹ * c i * x) = h ω' (x'⁻¹ * c i * x')) →
    ∃ χ : F → ZMod p, IsLocallyConstant χ ∧ (∀ x y, χ (x * y) = χ x + χ y) ∧
      ∀ ω, ∀ y ∈ MulAction.stabilizer F (r ω), χ y = h ω y
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
