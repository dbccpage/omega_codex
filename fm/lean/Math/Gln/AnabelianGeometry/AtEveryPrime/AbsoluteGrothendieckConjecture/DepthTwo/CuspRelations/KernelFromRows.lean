import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.KernelFromRows
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.GaussNormBound

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem seriesMatrixEval_oneSubSenMatrix_atEveryPrime (hp3 : 2 ≤ p) (hp2 : 2 ≤ p) {h R : ℕ} (k : ℕ)
    (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) (hIsMat : isNullColMatrix Th)
    (z : Fin h → ℂ_[p]) (hz : ∀ j, (1 + z j) ^ (p ^ k) = 1) :
    seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th) =
      1 - Matrix.of (senMatrixAt p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) z Th) := by
  classical
  have hzle : ∀ j, ‖z j‖ ≤ torsionPointRadius p k := fun j => torsion_norm_le_levelRadius_of_one_add_pow_eq_one p k _ (hz j)
  set c := sharpRootEpsilonSubOneAtEveryPrime p hp2 k with hc
  set S := tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) with hS
  have hTm : ∀ i j, senMatrixSeries p c Th i j ∈ S := fun i j => (senMatrix_mem_tateAlgebra_gaussNorm_le_atEveryPrime p hp3 k Th hIsMat i j).1
  let T' : Matrix (Fin R) (Fin R) S := fun i j => ⟨senMatrixSeries p c Th i j, hTm i j⟩
  let E := tateAlgebraEvalHom p hzle
  have h1 : S.subtype.mapMatrix T' = senMatrixSeries p c Th := by
    ext i j
    rfl
  have h2 : Matrix.of (senMatrixAt p c z Th) = E.mapMatrix T' := by
    ext i j
    rfl
  rw [oneSubSenMatrix, ← h1, ← map_one S.subtype.mapMatrix, ← map_sub, h2, ← map_one E.mapMatrix,
    ← map_sub]
  ext i j
  rfl

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
