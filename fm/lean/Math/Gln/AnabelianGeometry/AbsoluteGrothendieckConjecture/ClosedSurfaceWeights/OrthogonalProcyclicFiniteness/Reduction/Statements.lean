import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.Defs

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def crossedMapsSpanModCoboundaries : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    orthogonalProcyclicHypotheses p g a b c → ∃ d : F → measureModP p (procyclicCosetSpace c), cocyclePartsSpanCrossedMaps p c d

def cocyclePartsCoboundaryOnProcyclic : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    orthogonalProcyclicHypotheses p g a b c → ∀ d, cocyclePartsSpanCrossedMaps p c d → ∃ μ, isCoboundaryOnEdgeStabilisers p c d μ

def existsEquivariantProduct : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    orthogonalProcyclicHypotheses p g a b c → ∀ d μ, cocyclePartsSpanCrossedMaps p c d → isCoboundaryOnEdgeStabilisers p c d μ → ∃ mul ν, isEquivariantProduct p c d μ mul ν

def productQuadraticDefect : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    orthogonalProcyclicHypotheses p g a b c → ∀ d μ mul ν, cocyclePartsSpanCrossedMaps p c d → isCoboundaryOnEdgeStabilisers p c d μ → isEquivariantProduct p c d μ mul ν →
    ∃ κ, hasQuadraticDefect p c μ mul κ

def edgeQuadraticHasDistinctRoots : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    orthogonalProcyclicHypotheses p g a b c → ∀ d μ mul ν κ, cocyclePartsSpanCrossedMaps p c d → isCoboundaryOnEdgeStabilisers p c d μ → isEquivariantProduct p c d μ mul ν →
    hasQuadraticDefect p c μ mul κ → ∃ y y' : Fin k → ZMod p, ∀ i, y i ≠ y' i ∧
      y i ^ 2 - (1 + ν i) * y i - κ i = 0 ∧ y' i ^ 2 - (1 + ν i) * y' i - κ i = 0

def charactersFormReducedTree : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    orthogonalProcyclicHypotheses p g a b c → ∀ d μ mul ν κ (y y' : Fin k → ZMod p), cocyclePartsSpanCrossedMaps p c d → isCoboundaryOnEdgeStabilisers p c d μ →
    isEquivariantProduct p c d μ mul ν → hasQuadraticDefect p c μ mul κ → (∀ i, y i ≠ y' i ∧
      y i ^ 2 - (1 + ν i) * y i - κ i = 0 ∧ y' i ^ 2 - (1 + ν i) * y' i - κ i = 0) →
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : CompactSpace V) (_ : T2Space V)
      (_ : TotallyDisconnectedSpace V) (_ : MulAction F V) (_ : ContinuousSMul F V)
      (o t : procyclicCosetSpace c → V), isProfiniteTreeModP p c V o t ∧ isReducedTree c V o t

def reducedTreeEdgeOrbitBound : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    orthogonalProcyclicHypotheses p g a b c → ∀ (V : Type) [TopologicalSpace V] [CompactSpace V] [T2Space V]
      [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V),
      isProfiniteTreeModP p c V o t → isReducedTree c V o t → k + 2 ≤ 4 * g
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
