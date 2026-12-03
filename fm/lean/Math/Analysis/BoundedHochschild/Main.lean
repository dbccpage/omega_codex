import Analysis.BoundedHochschild.ProperlyInfinitePrimitives
import Analysis.BoundedHochschild.AveragedBarFaces
import Analysis.BoundedHochschild.NormalBarOperators
import Analysis.BoundedHochschild.MatrixBarLimits
import Analysis.BoundedHochschild.BarInsertionFormula
import Analysis.BoundedHochschild.CountableMatrixProjection
import Analysis.BoundedHochschild.AlgebraicMatrixPrimitives
import Analysis.BoundedHochschild.MultimodularInsertion
import Analysis.BoundedHochschild.MatrixAverageLimits
import Analysis.BoundedHochschild.NormalCochainTransport
import Analysis.BoundedHochschild.FiniteGroupModuleAverages
import Analysis.BoundedHochschild.CountableMatrixGroups
import Analysis.BoundedHochschild.MultimodularGenerators
import Analysis.BoundedHochschild.NormalMultimodularClosure
import Analysis.BoundedHochschild.CountableMatrixPrimitives
import Analysis.BoundedHochschild.MultimodularMatrixBound
import Analysis.BoundedHochschild.CompletelyBoundedPrimitives
import Analysis.BoundedHochschild.RightModuleProjection
import Analysis.BoundedHochschild.Conditional
import Analysis.BoundedHochschild.CentralVanishing
import Analysis.BoundedHochschild.TracialDecomposition
import Analysis.BoundedHochschild.AbelianPrimitives
import Analysis.BoundedHochschild.OperatorTypeI
import Analysis.BoundedHochschild.AbelianTypeI
import Analysis.BoundedHochschild.FiniteCentralDecomposition
import Analysis.BoundedHochschild.TypeICentralDecomposition
import Analysis.BoundedHochschild.CenterAveragingReduction
import Analysis.BoundedHochschild.NormalStatePartitions
import Analysis.BoundedHochschild.TraceFreeComparison
import Analysis.BoundedHochschild.TypeIICharacterization
import Analysis.BoundedHochschild.FiniteIncreasingComparison
import Analysis.BoundedHochschild.NormalOrbitHull
import Analysis.BoundedHochschild.NormalOrderIntervals
import Analysis.BoundedHochschild.OrthogonalProjectionSums
import Analysis.BoundedHochschild.PositiveCompleteAdditivity
import Analysis.BoundedHochschild.WeakPredual
import Analysis.BoundedHochschild.MinimalIsometricOrbit
import Analysis.BoundedHochschild.FiniteTracialDecomposition
import Analysis.BoundedHochschild.HomogeneousTypeIPrimitives
import Analysis.BoundedHochschild.FiniteTypeIVanishing
import Analysis.BoundedHochschild.ClassicalVanishingReduction
import Analysis.BoundedHochschild.InfiniteMatrixColumns
import Analysis.BoundedHochschild.ProperlyInfiniteMatrixSystems
import Analysis.BoundedHochschild.MatrixAmplification
import Analysis.BoundedHochschild.CompletelyBoundedRows
import Analysis.BoundedHochschild.MinimalRightAverages
import Analysis.BoundedHochschild.RightModuleFixedPoints
import Analysis.BoundedHochschild.WeakCompletelyBoundedClosure
import Analysis.BoundedHochschild.NormalGNSWeakTopology
import Analysis.BoundedHochschild.NormalGNSMatrices
import Analysis.BoundedHochschild.StinespringEmbedding
import Analysis.BoundedHochschild.UnitalPositiveExtension
import Analysis.BoundedHochschild.PositiveUnitBlocks
import Analysis.BoundedHochschild.CompletelyBoundedFactorization
import Analysis.BoundedHochschild.NormalFactorCandidates
import Analysis.BoundedHochschild.RepresentedAveragingConvexity
import Analysis.BoundedHochschild.AveragingOrbitFactorization
import Analysis.BoundedHochschild.InfiniteAveragingLimits
import Analysis.BoundedHochschild.InfiniteInvariantFamilies
import Analysis.BoundedHochschild.InfiniteRepresentedFamilies
import Analysis.BoundedHochschild.CentralSupportNormalizedRows
import Analysis.BoundedHochschild.PositiveProjectionGap
import Analysis.BoundedHochschild.RightModuleAveragingExistence
import Analysis.BoundedHochschild.SimultaneousModuleAverages

namespace OAI

noncomputable section

namespace BoundedHochschild
namespace KadisonRingrose

open scoped ComplexOrder

universe u

/-- Every bounded higher cocycle on a von Neumann algebra has a bounded
primitive. No complete-boundedness or normality assumption is required. -/
theorem bounded_primitive
    {M X : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (e : StrongDual ℂ X ≃ₗᵢ⋆[ℂ] M) {n : ℕ} (f : Cochain M (n + 2))
    (hf : differential f = 0) :
    ∃ g : Cochain M (n + 1), differential g = f := by
  obtain ⟨g, hg⟩ := primitive_of_properlyInfinite_input e properlyInfiniteVanishingInput f
    ((differential_eq_zero_iff f).mp hf)
  refine ⟨g, ?_⟩
  ext x
  simpa only [differential_apply] using hg x

/-- Theorem 1.1: ordinary bounded Hochschild cohomology vanishes in every
degree at least two, with the actual image of the differential. -/
theorem vanishing
    {M : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M] [WStarAlgebra M]
    (k : ℕ) (hk : 2 ≤ k) :
    (∀ f : Cochain M k, differential f = 0 →
      ∃ g : Cochain M (k - 1), incomingDifferential M k g = f) ∧
    Subsingleton (Cohomology M k) := by
  obtain ⟨X, hX, hXS, hXC, ⟨e⟩⟩ := WStarAlgebra.exists_predual (M := M)
  let := hX
  let := hXS
  let := hXC
  exact vanishing_of_published_inputs (centralDecompositionInput e) classicalVanishingInput k hk

/-- A separately normal higher cocycle on a tracial type II₁ algebra has an
actual bounded primitive with norm at most its own norm. -/
theorem normal_tracial_primitive
    {M X : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (e : StrongDual ℂ X ≃ₗᵢ⋆[ℂ] M) (τ : M →ₚ[ℂ] ℂ)
    (hτ : TraceInPredual e τ) (htr : ∀ a b : M, τ (a * b) = τ (b * a))
    (hfaith : ∀ a : M, τ (star a * a) = 0 → a = 0) (h1 : τ 1 = 1)
    (hII : PopaTypeII.NoTypeICentralPart M) {n : ℕ}
    (f : Cochain M (n + 2)) (hf : differential f = 0)
    (hn : SeparatelyNormal e f) :
    ∃ g : Cochain M (n + 1), ‖g‖ ≤ ‖f‖ ∧ differential g = f := by
  obtain ⟨g, hgn, hg⟩ := source_tracial_primitive e τ hτ htr hfaith h1 hII f
    ((differential_eq_zero_iff f).mp hf)
    ((separatelyNormal_iff_tracialSeparatelyNormal e f).mp hn)
  refine ⟨g, hgn, ?_⟩
  ext x
  simpa only [differential_apply] using hg x

end KadisonRingrose
end BoundedHochschild

end

end OAI
