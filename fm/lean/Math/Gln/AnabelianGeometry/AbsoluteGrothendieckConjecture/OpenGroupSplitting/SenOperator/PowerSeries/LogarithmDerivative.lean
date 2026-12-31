import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogBoundedDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.LogarithmUniqueness

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e : ℕ}
  {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem derivation_E_logCoordinate_eq_sum (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (k : Fin (d + 1 + e)) :
    senDerivation₂ p d e c th (invMatrixLogCoordinate c up k) =
      ∑ j, C ((1 : Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℂ_[p]) k (Fin.castAdd e j)) *
        invMatrixLogCoordinate c up (Fin.castAdd e j) := by
  rw [invMatrixLogCoordinate, senOperatorE_sum]
  simp_rw [senOperatorE_C_mul, senOperatorE_log, derivationCoeffSeries, th_eq_logCoordinate_castAdd₂ hHT hL,
    ← linearFormMatrix_left (c := c) (up := up), Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← map_sum, ← linearFormMatrixInv_mul_linearFormMatrix hHT, Matrix.mul_apply]

theorem log_derivation_E_th_eq_and_u_eq_zero (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) :
    (∀ j, senDerivation₂ p d e c th (th j) = th j) ∧ ∀ l, senDerivation₂ p d e c th (u l) = 0 := by
  classical
  refine ⟨fun j => ?_, fun l => ?_⟩
  · conv_lhs => rw [th_eq_logCoordinate_castAdd₂ hHT hL j]
    rw [derivation_E_logCoordinate_eq_sum hHT hL, th_eq_logCoordinate_castAdd₂ hHT hL j]
    simp [Matrix.one_apply, Fin.castAdd_inj]
  · rw [u_eq_logCoordinate_natAdd₂ hHT hL l, derivation_E_logCoordinate_eq_sum hHT hL]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.one_apply_ne (natAdd_ne_castAdd₂ j l), map_zero, zero_mul]

theorem log_derivationCoeffSeries_mem_tateAlgebraEqualRadius (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (i : Fin (d + 1 + e)) : derivationCoeffSeries c th i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r :=
  sum_mem fun j _ => mul_mem (isRestricted_C _ _) (by
    rw [th_eq_logCoordinate_castAdd₂ hHT hL j]; exact invMatrixLogCoordinate_mem _ hr0 hr1)

theorem log_derivation_E_linear_and_bounded (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    (∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r,
      senDerivation₂ p d e c th f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) ∧
    (∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r,
      senDerivation₂ p d e c th (f + f') = senDerivation₂ p d e c th f + senDerivation₂ p d e c th f') ∧
    (∀ (a : ℂ_[p]), ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r,
      senDerivation₂ p d e c th (C a * f) = C a * senDerivation₂ p d e c th f) ∧
    (∃ Cd : ℝ, ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r,
      polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => r) (senDerivation₂ p d e c th f) ≤
        Cd * polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => r) f) ∧
    (∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r,
      senDerivation₂ p d e c th (f * f') = senDerivation₂ p d e c th f * f' + f * senDerivation₂ p d e c th f') := by
  have hrh : ∀ _ : Fin (d + 1 + e), (0 : ℝ) < r := fun _ => hr0
  have hI0 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateAlgebraProperties_thm ℂ_[p] (d + 1 + e)
  have hnorm := hI0.1 (fun _ => r) hrh
  have hmul := hI0.2.1 (fun _ => r) hrh
  have hA : ∀ i, (1 + X i) * derivationCoeffSeries c th i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r := fun i =>
    mul_mem (one_add_X_mem_tateAlgebra r i) (log_derivationCoeffSeries_mem_tateAlgebraEqualRadius hHT hL hr0.le hr1 i)
  have hT : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r, ∀ i,
      (1 + X i) * derivationCoeffSeries c th i * pderiv (R := ℂ_[p]) i f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r :=
    fun f hf i => mul_mem (hA i) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.isRestricted_powerSeriesPartialDeriv hrh i hf)
  refine ⟨fun f hf => ?_, fun f _ f' _ => senOperatorE_add th f f',
    fun a f _ => senOperatorE_C_mul th a f, ?_, fun f _ f' _ => senOperatorE_leibniz th f f'⟩
  · rw [senDerivation₂]
    exact sum_mem fun i _ => by simpa [derivationCoeffSeries] using hT f hf i
  · refine ⟨∑ i, polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => r) ((1 + X i) * derivationCoeffSeries c th i) / r,
      fun f hf => ?_⟩
    have hE : senDerivation₂ p d e c th f = ∑ i, (1 + X i) * derivationCoeffSeries c th i * pderiv (R := ℂ_[p]) i f := by
      simp [senDerivation₂, derivationCoeffSeries]
    rw [hE]
    refine (polyradiusGaussNorm_sum_le hr0 _ _ (hT f hf)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hd : pderiv (R := ℂ_[p]) i f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.isRestricted_powerSeriesPartialDeriv hrh i hf
    rw [hmul _ (hA i) _ hd]
    have h1 := (hnorm.1 _ (hA i)).1
    have h2 : polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => r) (pderiv (R := ℂ_[p]) i f) ≤
        polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => r) f / r := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_powerSeriesPartialDeriv_le hrh i hf
    calc polyradiusGaussNorm (fun _ => r) ((1 + X i) * derivationCoeffSeries c th i) *
          polyradiusGaussNorm (fun _ => r) (pderiv (R := ℂ_[p]) i f)
        ≤ polyradiusGaussNorm (fun _ => r) ((1 + X i) * derivationCoeffSeries c th i) *
          (polyradiusGaussNorm (fun _ => r) f / r) := mul_le_mul_of_nonneg_left h2 h1
      _ = _ := by ring

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O
