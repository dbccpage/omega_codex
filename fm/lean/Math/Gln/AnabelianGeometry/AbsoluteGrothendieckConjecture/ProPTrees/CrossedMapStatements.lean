import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements
namespace AbsoluteGrothendieck.ProPTreeDecomposition
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def TreeCocycleSpans : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), ProP p F → SurfSys p ⊤ g a b → isProfiniteTreeModP p c V o t →
    (∀ s, MaxCyc (c s)) → NoPartIsCoboundary p c o t → ∀ v0 u, IsTreeCrossedMap p c o t v0 u → isCrossedMeasureMap p u → cocyclePartsSpanCrossedMaps p c u
def CrossingHomNeZero : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), ProP p F → SurfSys p ⊤ g a b → isProfiniteTreeModP p c V o t →
    (∀ s, MaxCyc (c s)) → NoPartIsCoboundary p c o t → ∀ s, (∃ l ∈ locallyConstantHomsZMod p F, l (c s) ≠ 0) → ∀ f : locallyConstantModP p V,
      (∀ e, f (t e) - f (o e) = edgeOrbitIndicator p c s e) → ∃ (z : F) (v : V), f (z • v) ≠ f v
end
end AbsoluteGrothendieck.ProPTreeDecomposition
