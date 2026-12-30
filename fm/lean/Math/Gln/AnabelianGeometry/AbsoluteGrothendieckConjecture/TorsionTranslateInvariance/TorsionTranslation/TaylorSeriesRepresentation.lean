import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.BoundedSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslation.TaylorSeries

namespace AbsoluteGrothendieck.W72.TorsionTranslation
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]

def tbH (y : CC) (n : ℕ) (g : PowerSeries CC) : PowerSeries CC :=
  (fun u => PowerSeries.derivative (R := CC) u + PowerSeries.C y * u)^[n] g

theorem twistedIteratedDeriv_succ (y : CC) (n : ℕ) (g : PowerSeries CC) :
    tbH y (n + 1) g = PowerSeries.derivative (R := CC) (tbH y n g) + PowerSeries.C y * tbH y n g := by
  simp only [tbH, Function.iterate_succ_apply']

theorem taylor_derivative_es_mul (y : CC) (u : PowerSeries CC) :
    PowerSeries.derivative (R := CC) (es y * u) = es y * (PowerSeries.derivative (R := CC) u + PowerSeries.C y * u) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, AbsoluteGrothendieck.W71.Sn.chainRule_derivative_es]; ring

theorem conv_twistedIteratedDeriv {r : ℝ} (hr : 0 < r) (y : CC) (n : ℕ) {g : PowerSeries CC} (hg : Conv r g) :
    Conv r (tbH y n g) := by
  induction n with
  | zero => simpa [tbH] using hg
  | succ n ih => rw [twistedIteratedDeriv_succ]; exact conv_add hr.le (conv_deriv hr ih) (conv_mul hr.le (conv_C y) ih)

theorem iterate_derivative_sum_es_mul {ι : Type} (T : Finset ι) (y : ι → CC) (g : ι → PowerSeries CC) (n : ℕ) :
    (PowerSeries.derivative (R := CC))^[n] (∑ a ∈ T, es (y a) * g a) = ∑ a ∈ T, es (y a) * tbH (y a) n (g a) := by
  induction n with
  | zero => simp [tbH]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [taylor_derivative_es_mul, twistedIteratedDeriv_succ]

theorem coeff_es_mul_eq_constantCoeff_div_factorial (y : CC) (g : PowerSeries CC) (n : ℕ) :
    PowerSeries.coeff n (es y * g) = PowerSeries.constantCoeff (tbH y n g) / (n.factorial : CC) := by
  have h1 := PowerSeries.constantCoeff_iterate_derivative (es y * g) n
  have h2 := iterate_derivative_sum_es_mul {()} (fun _ => y) (fun _ => g) n
  simp only [Finset.sum_singleton] at h2
  rw [h2, map_mul, AbsoluteGrothendieck.W71.Sn.chainRule_constantCoeff_es, one_mul] at h1
  have h3 : ((n.factorial : ℕ) : CC) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [h1, mul_div_cancel_left₀ _ h3]

theorem conv_of_le_radius {r r' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r') {g : PowerSeries CC} (hg : Conv r' g) :
    Conv r g := by
  refine squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr n)) (fun n => ?_) hg
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrr n) (norm_nonneg _)

end
end AbsoluteGrothendieck.W72.TorsionTranslation
