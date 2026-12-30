import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.MinorsTateAlgebra
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.GaussNormBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo.D
  MvPowerSeries Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem gaussNorm_oneSubSenMatrix_entry_le_atEveryPrime (hp2 : 2 ≤ p) {h R : ℕ} (k : ℕ)
    (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) (hTh : isNullColMatrix Th)
    (i j : Fin R) :
    oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th i j ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p k) (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th i j) ≤
        max 1 (matrixSupNorm Th) := by
  have hp3 : 2 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hr : 0 < torsionPointRadius p k := torsionRadius_pos (p := p) k
  obtain ⟨hT1, hT2⟩ := senMatrix_mem_tateAlgebra_gaussNorm_le_atEveryPrime p hp3 k Th hTh i j
  have h1 : (1 : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin h) ℂ_[p])) i j ∈
      tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p k)
        ((1 : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin h) ℂ_[p])) i j) ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs
    · have h2 := polyradiusGaussNorm_C (C' := ℂ_[p]) (fun _ : Fin h => torsionPointRadius p k) 1
      rw [map_one, norm_one] at h2
      exact ⟨(tateAlgebraEqualRadius ℂ_[p] h _).one_mem, h2.le⟩
    · refine ⟨(tateAlgebraEqualRadius ℂ_[p] h _).zero_mem, ?_⟩
      rw [polyradiusGaussNorm, MvPowerSeries.gaussNorm_zero _ _ norm_zero]
      norm_num
  unfold oneSubSenMatrix
  rw [Matrix.sub_apply, sub_eq_add_neg]
  have hn := (tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)).neg_mem hT1
  refine ⟨add_mem h1.1 hn, (gaussNorm_equalRadius_add_le_max hr h1.1 hn).trans (max_le_max h1.2 ?_)⟩
  rw [secondMoment_gauss_neg p]
  exact hT2

theorem minorsTateGaussBound_holds_atEveryPrime : minorsTateGaussBoundAtEveryPrime p := by
  intro hp2 h R m k Th hTh I J
  have hr : 0 < torsionPointRadius p k := torsionRadius_pos (p := p) k
  have hB : 0 ≤ max 1 (matrixSupNorm Th) := le_trans zero_le_one (le_max_left _ _)
  unfold sortedMinor
  split_ifs with hIJ
  · exact gaussNorm_det_le_pow p hr hB _ fun a b => gaussNorm_oneSubSenMatrix_entry_le_atEveryPrime p hp2 k Th hTh _ _
  · refine ⟨(tateAlgebraEqualRadius ℂ_[p] h _).zero_mem, ?_⟩
    rw [polyradiusGaussNorm, MvPowerSeries.gaussNorm_zero _ _ norm_zero]
    exact pow_nonneg hB m

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
