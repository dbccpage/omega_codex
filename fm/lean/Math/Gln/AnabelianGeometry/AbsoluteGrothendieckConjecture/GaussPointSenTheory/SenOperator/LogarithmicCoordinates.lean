import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogBoundedDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmAction

namespace AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e : ℕ}
  {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem exists_logCoordinates (hHT : isHodgeTateDatum p d e act c up) : ∃ th u, isLogHodgeTateDecomposition p d e c up th u := by
  exact ⟨_, _, invMatrixLogCoordinate_logId hHT⟩

theorem logCoordinates_mem_tateAlgebra (hHT : isHodgeTateDatum p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    (∀ j, th j ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) ∧ ∀ l, u l ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r := by
  exact ⟨fun j => by rw [th_eq_logCoordinate_castAdd hHT hL j]; exact invMatrixLogCoordinate_mem _ hr0.le hr1,
    fun l => by rw [u_eq_logCoordinate_natAdd hHT hL l]; exact invMatrixLogCoordinate_mem _ hr0.le hr1⟩

theorem logCoordinates_jacobian_invertible (hHT : isHodgeTateDatum p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) :
    IsUnit (Matrix.of fun k j : Fin (d + 1 + e) =>
      coeff (Finsupp.single j 1) (Fin.append th u k)).det := by
  have hJ : (Matrix.of fun k j : Fin (d + 1 + e) =>
      coeff (Finsupp.single j 1) (Fin.append th u k)) = linearFormMatrixInv c up := by
    ext k j
    rw [Matrix.of_apply, append_eq_logCoordinate hHT hL, coeff_single_logCoordinate]
  rw [hJ]
  exact Matrix.isUnit_nonsing_inv_det _ (linearFormMatrix_unit hHT)

theorem action_logCoordinates (hHT : isHodgeTateDatum p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (σ : padicInertiaSubgroup p) :
    (∀ j, inertiaPowerSeriesAction p act σ (th j) = C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) * th j) ∧
      ∀ l, inertiaPowerSeriesAction p act σ (u l) = u l := by
  exact log_action_th_and_u hHT hL σ

theorem senOperatorE_logCoordinates (hHT : isHodgeTateDatum p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) :
    (∀ j, senDerivation₂ p d e c th (th j) = th j) ∧ ∀ l, senDerivation₂ p d e c th (u l) = 0 := by
  exact log_senOperatorE_th_and_u hHT hL

theorem log_senOperatorE_bounded_derivation (hHT : isHodgeTateDatum p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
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
  exact log_senOperatorE_isDerivation_bounded hHT hL hr0 hr1

end

end AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
