import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.GaussNormBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.TorsionPointRadius
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.GaussNormTrace

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem le_finrank_ker_of_independent_rows {K : Type} [Field K] (g : ℕ) (N : Matrix (Fin (g * 2)) (Fin (g * 2)) K)
    (w : Fin g → Fin (g * 2) → K) (hw : LinearIndependent K w)
    (hN : ∀ j, Matrix.vecMul (w j) N = 0) :
    g * 2 - g ≤ Module.finrank K (LinearMap.ker (Matrix.toLin' N)) := by
  have hmem : ∀ j, w j ∈ LinearMap.ker (Matrix.toLin' Nᵀ) := fun j => by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_transpose, hN j]
  let w' : Fin g → LinearMap.ker (Matrix.toLin' Nᵀ) := fun j => ⟨w j, hmem j⟩
  have hli : LinearIndependent K w' :=
    LinearIndependent.of_comp (LinearMap.ker (Matrix.toLin' Nᵀ)).subtype hw
  have h1 := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' N)
  have h3 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' Nᵀ)
  have h4 : Module.finrank K (LinearMap.range (Matrix.toLin' N)) = N.rank := rfl
  have h5 : Module.finrank K (LinearMap.range (Matrix.toLin' Nᵀ)) = Nᵀ.rank := rfl
  rw [Matrix.rank_transpose] at h5
  rw [Module.finrank_fin_fun] at h2 h3
  omega

theorem seriesMatrixEval_oneSubSenMatrix (hp3 : 3 ≤ p) (hp2 : p ≠ 2) {h R : ℕ} (k : ℕ)
    (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) (hIsMat : isNullColMatrix Th)
    (z : Fin h → ℂ_[p]) (hz : ∀ j, (1 + z j) ^ (p ^ k) = 1) :
    seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th) =
      1 - Matrix.of (senMatrixAt p (sharpRootEpsilonSubOne p hp2 k) z Th) := by
  classical
  have hzle : ∀ j, ‖z j‖ ≤ torsionPointRadius p k := fun j => torsion_norm_le_levelRadius_of_one_add_pow_eq_one p k _ (hz j)
  set c := sharpRootEpsilonSubOne p hp2 k with hc
  set S := tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) with hS
  have hTm : ∀ i j, senMatrixSeries p c Th i j ∈ S := fun i j => (senMatrix_mem_tateAlgebra_gaussNorm_le p hp3 k Th hIsMat i j).1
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
