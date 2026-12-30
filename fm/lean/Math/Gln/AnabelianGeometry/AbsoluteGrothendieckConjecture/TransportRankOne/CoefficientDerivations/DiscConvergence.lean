import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CoefficientDerivations.FiniteExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.Basic

namespace AbsoluteGrothendieck.TransportRankOne.Der
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {r : ℝ}

theorem convergesOnDisc_add (hr : 0 ≤ r) {f g : PowerSeries CC} (hf : Conv r f) (hg : Conv r g) : Conv r (f + g) := by
  have h0 := hf.add hg
  rw [add_zero] at h0
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h0
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr n)

theorem convergesOnDisc_C_mul (c : CC) {g : PowerSeries CC} (hg : Conv r g) : Conv r (PowerSeries.C c * g) := by
  have h0 := hg.const_mul ‖c‖
  rw [mul_zero] at h0
  refine h0.congr fun n => ?_
  rw [PowerSeries.coeff_C_mul, norm_mul, mul_assoc]

theorem convergesOnDisc_X_mul {g : PowerSeries CC} (hg : Conv r g) : Conv r (PowerSeries.X * g) := by
  unfold Conv
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have h0 := hg.const_mul r
  rw [mul_zero] at h0
  refine h0.congr fun n => ?_
  rw [PowerSeries.coeff_succ_X_mul, pow_succ]
  ring

theorem conv_D {K : Subfield CC} {D : CC → CC} {M : ℝ} (hM : ∀ a ∈ K, ‖D a‖ ≤ M * ‖a‖) (hr : 0 ≤ r)
    {g : PowerSeries CC} (hgK : g ∈ subfieldCoeffSeries K) (hg : Conv r g) : Conv r (CoefficientwiseDerivation₂ D g) := by
  have h0 := hg.const_mul M
  rw [mul_zero] at h0
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h0
  simp only [CoefficientwiseDerivation₂, PowerSeries.coeff_mk]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hM _ (hgK n)) (pow_nonneg hr n)

theorem convergesOnDisc_one : Conv r (1 : PowerSeries CC) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [PowerSeries.coeff_one, if_neg (by omega)]
  simp

end
end AbsoluteGrothendieck.TransportRankOne.Der
