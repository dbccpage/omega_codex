import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.LogarithmStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.TorsionPointVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.LeibnizRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.Linearity

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def seriesScaledCoords {h : ℕ} (c : ℂ_[p]) (F : MvPowerSeries (Fin h) ℂ_[p]) :
    Fin 1 × (Fin h →₀ ℕ) → ℂ_[p] :=
  fun x => coeff x.2 F * c ^ x.2.degree

def ringDerivativeOperator {h : ℕ} (c : ℂ_[p]) (Θ : Fin 1 × (Fin h →₀ ℕ) → Fin 1 × (Fin h →₀ ℕ) → ℂ_[p])
    (F : MvPowerSeries (Fin h) ℂ_[p]) : MvPowerSeries (Fin h) ℂ_[p] :=
  sequenceToTateSeries c (infiniteMatrixMulVec p Θ (seriesScaledCoords p c F)) 0

variable {p}

theorem sequenceToTateSeries_seriesScaledCoords {h : ℕ} {c : ℂ_[p]} (hc : c ≠ 0) (F : MvPowerSeries (Fin h) ℂ_[p])
    (i : Fin 1) : sequenceToTateSeries c (seriesScaledCoords p c F) i = F := by
  ext M
  rw [sequenceToTateSeries_coeff]
  show coeff M F * c ^ M.degree * (c ^ M.degree)⁻¹ = coeff M F
  rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc), mul_one]

theorem seriesScaledCoords_sequenceToTateSeries {h : ℕ} {c : ℂ_[p]} (hc : c ≠ 0) (f : Fin 1 × (Fin h →₀ ℕ) → ℂ_[p]) :
    seriesScaledCoords p c (sequenceToTateSeries c f 0) = f := by
  apply sequenceToTateSeries_inj c hc
  funext i
  rw [sequenceToTateSeries_seriesScaledCoords hc, Subsingleton.elim i 0]

theorem seriesScaledCoords_c0 {h : ℕ} {c : ℂ_[p]} (hc : c ≠ 0) {F : MvPowerSeries (Fin h) ℂ_[p]}
    (hF : F ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖) : tendstoZeroCofinite p (seriesScaledCoords p c F) := by
  obtain ⟨v, hv, hvd⟩ := sequenceToTateSeries_onto c hc (fun _ : Fin 1 => F) (fun _ => hF)
  have : seriesScaledCoords p c F = v := by
    apply sequenceToTateSeries_inj c hc
    rw [hvd]
    funext i
    exact sequenceToTateSeries_seriesScaledCoords hc F i
  rw [this]
  exact hv

theorem gaussNorm_sequenceToTateSeries_eq_vectorSupNorm {h : ℕ} {c : ℂ_[p]} (hc : c ≠ 0) {v : Fin 1 × (Fin h →₀ ℕ) → ℂ_[p]}
    (hv : tendstoZeroCofinite p v) : polyradiusGaussNorm (fun _ : Fin h => ‖c‖) (sequenceToTateSeries c v 0) = vectorSupNorm p v := by
  rw [← vectorGaussNorm_sequenceToTateSeries c hc hv]
  have : sequenceToTateSeries c v = fun _ : Fin 1 => sequenceToTateSeries c v 0 := by
    funext i
    rw [Subsingleton.elim i 0]
  rw [this, vectorGaussNorm_fin_one]

theorem seriesScaledCoords_add {h : ℕ} (c : ℂ_[p]) (F G : MvPowerSeries (Fin h) ℂ_[p]) :
    seriesScaledCoords p c (F + G) = seriesScaledCoords p c F + seriesScaledCoords p c G := by
  funext x
  simp only [seriesScaledCoords, map_add, Pi.add_apply, add_mul]

theorem seriesScaledCoords_smul {h : ℕ} (c a : ℂ_[p]) (F : MvPowerSeries (Fin h) ℂ_[p]) :
    seriesScaledCoords p c (C a * F) = a • seriesScaledCoords p c F := by
  funext x
  simp only [seriesScaledCoords, coeff_C_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]

section D

variable {h : ℕ} {c : ℂ_[p]} (hc : c ≠ 0)
  {Θ : Fin 1 × (Fin h →₀ ℕ) → Fin 1 × (Fin h →₀ ℕ) → ℂ_[p]} (hΘ : isNullColMatrix Θ)
include hc hΘ

theorem ringDerivativeOperator_c0 {F : MvPowerSeries (Fin h) ℂ_[p]} (hF : F ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖) :
    tendstoZeroCofinite p (infiniteMatrixMulVec p Θ (seriesScaledCoords p c F)) :=
  (op_app_c0 hΘ (seriesScaledCoords_c0 hc hF)).1

theorem ringDerivativeOperator_mem {F : MvPowerSeries (Fin h) ℂ_[p]} (hF : F ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖) :
    ringDerivativeOperator p c Θ F ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖ :=
  sequenceToTateSeries_mem c hc (ringDerivativeOperator_c0 hc hΘ hF) 0

theorem ringDerivativeOperator_add {F G : MvPowerSeries (Fin h) ℂ_[p]} (hF : F ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖)
    (hG : G ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖) :
    ringDerivativeOperator p c Θ (F + G) = ringDerivativeOperator p c Θ F + ringDerivativeOperator p c Θ G := by
  unfold ringDerivativeOperator
  rw [seriesScaledCoords_add, op_app_add hΘ (seriesScaledCoords_c0 hc hF) (seriesScaledCoords_c0 hc hG),
    sequenceToTateSeries_add]
  rfl

theorem ringDerivativeOperator_smul (a : ℂ_[p]) (F : MvPowerSeries (Fin h) ℂ_[p]) :
    ringDerivativeOperator p c Θ (C a * F) = C a * ringDerivativeOperator p c Θ F := by
  unfold ringDerivativeOperator
  rw [seriesScaledCoords_smul, op_app_smul, sequenceToTateSeries_smul]

theorem ringDerivativeOperator_bd {F : MvPowerSeries (Fin h) ℂ_[p]} (hF : F ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖) :
    polyradiusGaussNorm (fun _ : Fin h => ‖c‖) (ringDerivativeOperator p c Θ F) ≤
      matrixSupNorm Θ * polyradiusGaussNorm (fun _ : Fin h => ‖c‖) F := by
  unfold ringDerivativeOperator
  rw [gaussNorm_sequenceToTateSeries_eq_vectorSupNorm hc (ringDerivativeOperator_c0 hc hΘ hF)]
  have h2 := (op_app_c0 hΘ (seriesScaledCoords_c0 hc hF)).2
  have h3 := gaussNorm_sequenceToTateSeries_eq_vectorSupNorm hc (seriesScaledCoords_c0 hc hF)
  rw [sequenceToTateSeries_seriesScaledCoords hc] at h3
  rw [h3]
  exact h2

end D

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
