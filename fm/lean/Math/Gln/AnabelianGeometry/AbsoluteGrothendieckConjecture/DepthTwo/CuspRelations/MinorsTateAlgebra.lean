import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.TorsionPointRadius
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.TorsionPointEvaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.GaussNormTrace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo.D
  MvPowerSeries Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem gaussNorm_prod_tateAlgebra {h : ℕ} {r : ℝ} (hr : 0 < r) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries (Fin h) ℂ_[p]) (hf : ∀ i ∈ s, f i ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    (∏ i ∈ s, f i) ∈ tateAlgebraEqualRadius ℂ_[p] h r ∧
      polyradiusGaussNorm (fun _ => r) (∏ i ∈ s, f i) = ∏ i ∈ s, polyradiusGaussNorm (fun _ => r) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using (tateAlgebraEqualRadius ℂ_[p] h r).one_mem, ?_⟩
    have h1 := polyradiusGaussNorm_C (C' := ℂ_[p]) (fun _ : Fin h => r) 1
    rw [map_one, norm_one] at h1
    simp [h1]
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨(tateAlgebraEqualRadius ℂ_[p] h r).mul_mem h1 h2.1, by rw [gaussNorm_equalRadius_mul hr h1 h2.1, h2.2]⟩

theorem gaussNorm_det_le_pow {h m : ℕ} {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (N : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin h) ℂ_[p]))
    (hN : ∀ a b, N a b ∈ tateAlgebraEqualRadius ℂ_[p] h r ∧ polyradiusGaussNorm (fun _ => r) (N a b) ≤ B) :
    N.det ∈ tateAlgebraEqualRadius ℂ_[p] h r ∧ polyradiusGaussNorm (fun _ => r) N.det ≤ B ^ m := by
  rw [Matrix.det_apply]
  refine sum_mem_and_polyradiusGaussNorm_sum_le p hr _ _ (pow_nonneg hB m) fun σ _ => ?_
  have hP := gaussNorm_prod_tateAlgebra p hr Finset.univ (fun i => N (σ i) i) fun i _ => (hN (σ i) i).1
  have hle : polyradiusGaussNorm (fun _ => r) (∏ i, N (σ i) i) ≤ B ^ m := by
    rw [hP.2]
    calc ∏ i, polyradiusGaussNorm (fun _ => r) (N (σ i) i) ≤ ∏ _i : Fin m, B :=
          Finset.prod_le_prod₀
            (fun i _ => MvPowerSeries.gaussNorm_nonneg _ _ _ fun _ => norm_nonneg _)
            fun i _ => (hN (σ i) i).2
      _ = B ^ m := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]
    exact ⟨hP.1, hle⟩
  · rw [hs, Units.neg_smul, one_smul]
    exact ⟨(tateAlgebraEqualRadius ℂ_[p] h r).neg_mem hP.1, by rw [secondMoment_gauss_neg p]; exact hle⟩

theorem gaussNorm_oneSubSenMatrix_entry_le (hp2 : p ≠ 2) {h R : ℕ} (k : ℕ)
    (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) (hTh : isNullColMatrix Th)
    (i j : Fin R) :
    oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th i j ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p k) (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th i j) ≤
        max 1 (matrixSupNorm Th) := by
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hr : 0 < torsionPointRadius p k := torsionRadius_pos (p := p) k
  obtain ⟨hT1, hT2⟩ := senMatrix_mem_tateAlgebra_gaussNorm_le p hp3 k Th hTh i j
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

theorem minorsTateGaussBound_holds : minorsTateGaussBound p := by
  intro hp2 h R m k Th hTh I J
  have hr : 0 < torsionPointRadius p k := torsionRadius_pos (p := p) k
  have hB : 0 ≤ max 1 (matrixSupNorm Th) := le_trans zero_le_one (le_max_left _ _)
  unfold sortedMinor
  split_ifs with hIJ
  · exact gaussNorm_det_le_pow p hr hB _ fun a b => gaussNorm_oneSubSenMatrix_entry_le p hp2 k Th hTh _ _
  · refine ⟨(tateAlgebraEqualRadius ℂ_[p] h _).zero_mem, ?_⟩
    rw [polyradiusGaussNorm, MvPowerSeries.gaussNorm_zero _ _ norm_zero]
    exact pow_nonneg hB m

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
