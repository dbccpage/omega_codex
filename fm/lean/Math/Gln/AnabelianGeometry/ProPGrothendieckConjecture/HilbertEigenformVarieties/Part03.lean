import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HilbertEigenformVarieties.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HilbertEigenformVarieties.HilbertEigenforms

noncomputable section
namespace HilbertEigenformVarieties
def ParallelWeightTwoVarietyOddDegree : Prop := ∀ (F : IntermediateField ℚ Qb) [NumberField F] (N : ℕ) (a : FinitePrime₅ F → ℂ) f, Odd' F → N ≠ 0 →
  IsParallelWeightTwoEigenform N a f → ∃ (K : IntermediateField ℚ ℂ) (g : ℕ) (A : AV F g) (ι : _), A.to.HasRealMultiplication K ι ∧ A.BelongsToEigensystem a (IntegersInComplex K) ι
end HilbertEigenformVarieties
