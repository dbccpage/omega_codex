import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslation.TranslationCommutesDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslation.TaylorSeriesHolomorphic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.RestrictionLogarithm

namespace AbsoluteGrothendieck.W72.TorsionTranslation
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {p : ℕ} [Fact p.Prime]
  {h : ℕ}

theorem D_onS (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (f : padicComplexPowerSeries p h) :
    PowerSeries.derivative (R := CC) (onS io β f) =
      ∑ i, PowerSeries.C (β (Pi.single i 1)) * onS io β (multiplicativePartialDeriv i f) := by
  rw [AbsoluteGrothendieck.W71.Sn.onS_deriv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [multiplicativePartialDeriv, AbsoluteGrothendieck.W71.Sn.onS_mul₂, AbsoluteGrothendieck.W71.Sn.onS_add, AbsoluteGrothendieck.W71.Sn.onS_one, AbsoluteGrothendieck.W71.Sn.onS_X]
  ring

theorem derivative_C_mul_series (c : CC) (F : PowerSeries CC) :
    PowerSeries.derivative (R := CC) (PowerSeries.C c * F) = PowerSeries.C c * PowerSeries.derivative (R := CC) F := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero]

theorem iterate_derivative_sum_C_mul {ι : Type} (s : Finset ι) (c : ι → CC) (F : ι → PowerSeries CC) (n : ℕ) :
    (PowerSeries.derivative (R := CC))^[n] (∑ i ∈ s, PowerSeries.C (c i) * F i) =
      ∑ i ∈ s, PowerSeries.C (c i) * (PowerSeries.derivative (R := CC))^[n] (F i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [derivative_C_mul_series, Function.iterate_succ_apply']

section Val
variable (P : PowerSeries CC → Prop) (v : PowerSeries CC → CC)
  (hPadd : ∀ f g, P f → P g → P (f + g)) (hPmul : ∀ f g, P f → P g → P (f * g)) (hPC : ∀ c, P (PowerSeries.C c))
  (hadd : ∀ f g, P f → P g → v (f + g) = v f + v g) (hmul : ∀ f g, P f → P g → v (f * g) = v f * v g)
  (hC : ∀ c, v (PowerSeries.C c) = c)

include hPadd hPmul hPC hadd hmul hC in
theorem pred_and_value_sum_C_mul {ι : Type} [DecidableEq ι] (s : Finset ι) (c : ι → CC) (F : ι → PowerSeries CC)
    (hF : ∀ i, P (F i)) :
    P (∑ i ∈ s, PowerSeries.C (c i) * F i) ∧ v (∑ i ∈ s, PowerSeries.C (c i) * F i) = ∑ i ∈ s, c i * v (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using hPC 0, ?_⟩
    rw [Finset.sum_empty, Finset.sum_empty, ← map_zero (PowerSeries.C (R := CC)), hC]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    have hb' := hPmul _ _ (hPC (c b)) (hF b)
    exact ⟨hPadd _ _ hb' ih.1, by rw [hadd _ _ hb' ih.1, hmul _ _ (hPC _) (hF b), hC, ih.2]⟩

end Val

end
end AbsoluteGrothendieck.W72.TorsionTranslation
