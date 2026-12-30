import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.DerivativeOperator

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section E

variable {h : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (P : Matrix (Fin h) (Fin h) ℂ_[p])

theorem logDerivation_eq_sum (F : MvPowerSeries (Fin h) ℂ_[p]) :
    logDerivation p P F = ∑ i, ∑ j, C (P i j) * (logOneAddXPadicComplex p i * ((1 + X j) * powerSeriesPartialDeriv j F)) := by
  unfold logDerivation invariantDerivationPadicComplex
  simp only [smul_eq_C_mul]

include hr0 in
theorem one_add_X_mul_partialDeriv_mem_tateAlgebra (j : Fin h) {F : MvPowerSeries (Fin h) ℂ_[p]}
    (hF : F ∈ tateAlgebraEqualRadius ℂ_[p] h r) : (1 + X j) * powerSeriesPartialDeriv j F ∈ tateAlgebraEqualRadius ℂ_[p] h r :=
  (tateAlgebraEqualRadius ℂ_[p] h r).mul_mem ((tateAlgebraEqualRadius ℂ_[p] h r).add_mem
    (tateAlgebraEqualRadius ℂ_[p] h r).one_mem (tate_X p r j)) (tate_d p hr0 j hF)

include hr0 hr1 in
theorem logDerivation_term_mem_tateAlgebra (i j : Fin h) {F : MvPowerSeries (Fin h) ℂ_[p]}
    (hF : F ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    C (P i j) * (logOneAddXPadicComplex p i * ((1 + X j) * powerSeriesPartialDeriv j F)) ∈ tateAlgebraEqualRadius ℂ_[p] h r :=
  (tateAlgebraEqualRadius ℂ_[p] h r).mul_mem (MvPowerSeries.isRestricted_C _ _)
    ((tateAlgebraEqualRadius ℂ_[p] h r).mul_mem (logOneAddX_mem_tateAlgebra p hr0.le hr1 i) (one_add_X_mul_partialDeriv_mem_tateAlgebra hr0 j hF))

include hr0 hr1 in
theorem logDerivation_mem_tateAlgebra {F : MvPowerSeries (Fin h) ℂ_[p]} (hF : F ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    logDerivation p P F ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
  rw [logDerivation_eq_sum]
  exact Subring.sum_mem _ fun i _ => Subring.sum_mem _ fun j _ => logDerivation_term_mem_tateAlgebra hr0 hr1 P i j hF

theorem logDerivation_add (F G : MvPowerSeries (Fin h) ℂ_[p]) :
    logDerivation p P (F + G) = logDerivation p P F + logDerivation p P G := by
  simp only [logDerivation_eq_sum, map_add, mul_add, Finset.sum_add_distrib]

theorem logDerivation_C_mul (a : ℂ_[p]) (F : MvPowerSeries (Fin h) ℂ_[p]) :
    logDerivation p P (C a * F) = C a * logDerivation p P F := by
  rw [logDerivation_eq_sum, logDerivation_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : powerSeriesPartialDeriv j (C a * F) = C a * powerSeriesPartialDeriv j F := by
    rw [← smul_eq_C_mul, (powerSeriesPartialDeriv j).map_smul, smul_eq_C_mul]
  rw [hd]
  ring

theorem logDerivation_leibniz (F G : MvPowerSeries (Fin h) ℂ_[p]) :
    logDerivation p P (F * G) = logDerivation p P F * G + F * logDerivation p P G := by
  rw [logDerivation_eq_sum, logDerivation_eq_sum, logDerivation_eq_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

def logDerivationBound (r : ℝ) : ℝ :=
  ∑ i, ∑ j, ‖P i j‖ * polyradiusGaussNorm (fun _ : Fin h => r) (logOneAddXPadicComplex p i) / r

include hr0 hr1 in
theorem gaussNorm_logDerivation_le {F : MvPowerSeries (Fin h) ℂ_[p]} (hF : F ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    polyradiusGaussNorm (fun _ : Fin h => r) (logDerivation p P F) ≤
      logDerivationBound P r * polyradiusGaussNorm (fun _ : Fin h => r) F := by
  have hI0 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateAlgebraProperties_thm ℂ_[p] h
  have hnorm := hI0.1 (fun _ => r) (fun _ => hr0)
  have hmul := hI0.2.1 (fun _ => r) (fun _ => hr0)
  have hder := hI0.2.2.2.1 (fun _ => r) (fun _ => hr0)
  have hgF : 0 ≤ polyradiusGaussNorm (fun _ : Fin h => r) F := polyradiusGaussNorm_nonneg _ _
  have hLn : ∀ i, 0 ≤ polyradiusGaussNorm (fun _ : Fin h => r) (logOneAddXPadicComplex p i) := fun i => polyradiusGaussNorm_nonneg _ _
  have hterm : ∀ i j, 0 ≤ ‖P i j‖ * polyradiusGaussNorm (fun _ : Fin h => r) (logOneAddXPadicComplex p i) / r :=
    fun i j => div_nonneg (mul_nonneg (norm_nonneg _) (hLn i)) hr0.le
  have hB : ∀ i j, ‖P i j‖ * polyradiusGaussNorm (fun _ : Fin h => r) (logOneAddXPadicComplex p i) / r ≤ logDerivationBound P r := by
    intro i j
    unfold logDerivationBound
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, ‖P i j‖ *
      polyradiusGaussNorm (fun _ : Fin h => r) (logOneAddXPadicComplex p i) / r) (fun i _ => Finset.sum_nonneg fun j _ =>
        hterm i j) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => ‖P i j‖ * polyradiusGaussNorm (fun _ : Fin h => r)
      (logOneAddXPadicComplex p i) / r) (fun j _ => hterm i j) (Finset.mem_univ j)
  have hB0 : 0 ≤ logDerivationBound P r :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm i j
  have h1X : ∀ j : Fin h, polyradiusGaussNorm (fun _ : Fin h => r) (1 + X j : MvPowerSeries (Fin h) ℂ_[p]) ≤ 1 := by
    intro j
    have h1 : polyradiusGaussNorm (fun _ : Fin h => r) (1 : MvPowerSeries (Fin h) ℂ_[p]) = 1 := by
      have := hnorm.2.2.1 1
      rwa [map_one, norm_one] at this
    refine (hnorm.2.1 _ (tateAlgebraEqualRadius ℂ_[p] h r).one_mem _ (tate_X p r j)).trans ?_
    rw [h1, hnorm.2.2.2 j]
    exact max_le le_rfl hr1.le
  rw [logDerivation_eq_sum]
  refine der_gauss_sum hr0 _ _ (fun i _ => Subring.sum_mem _ fun j _ =>
    logDerivation_term_mem_tateAlgebra hr0 hr1 P i j hF) (mul_nonneg hB0 hgF) fun i _ => ?_
  refine der_gauss_sum hr0 _ _ (fun j _ => logDerivation_term_mem_tateAlgebra hr0 hr1 P i j hF)
    (mul_nonneg hB0 hgF) fun j _ => ?_
  have hL := logOneAddX_mem_tateAlgebra p hr0.le hr1 i
  have hd := (hder j F hF)
  have hX1 : (1 + X j : MvPowerSeries (Fin h) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] h r :=
    (tateAlgebraEqualRadius ℂ_[p] h r).add_mem (tateAlgebraEqualRadius ℂ_[p] h r).one_mem (tate_X p r j)
  rw [hmul _ (MvPowerSeries.isRestricted_C _ _) _
      ((tateAlgebraEqualRadius ℂ_[p] h r).mul_mem hL (one_add_X_mul_partialDeriv_mem_tateAlgebra hr0 j hF)),
    hmul _ hL _ (one_add_X_mul_partialDeriv_mem_tateAlgebra hr0 j hF), hmul _ hX1 _ hd.1, hnorm.2.2.1]
  calc ‖P i j‖ * (polyradiusGaussNorm (fun _ : Fin h => r) (logOneAddXPadicComplex p i) *
        (polyradiusGaussNorm (fun _ : Fin h => r) (1 + X j : MvPowerSeries (Fin h) ℂ_[p]) * polyradiusGaussNorm (fun _ : Fin h => r) (powerSeriesPartialDeriv j F)))
      ≤ ‖P i j‖ * (polyradiusGaussNorm (fun _ : Fin h => r) (logOneAddXPadicComplex p i) *
        (1 * (polyradiusGaussNorm (fun _ : Fin h => r) F / r))) := by
        gcongr
        all_goals first | exact polyradiusGaussNorm_nonneg _ _ | exact h1X j | exact hd.2
    _ = ‖P i j‖ * polyradiusGaussNorm (fun _ : Fin h => r) (logOneAddXPadicComplex p i) / r *
        polyradiusGaussNorm (fun _ : Fin h => r) F := by ring
    _ ≤ logDerivationBound P r * polyradiusGaussNorm (fun _ : Fin h => r) F := by gcongr; exact hB i j

end E

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
