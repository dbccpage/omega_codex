import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Truncations.DifferentiableJetsSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightJets.RestrictionSpan

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.Js
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Js MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC]

def rowMonomial {h R k : ℕ} (ri : Fin R × multiIndexDegLe h k) (r : Fin R) : padicComplexPowerSeries p h :=
  if r = ri.1 then shiftedMonomial (0 : Fin h → ℂ_[p]) ri.2.1 else 0

theorem truncation_onS_eq_sum_jetCoefficients {h R : ℕ} (k : ℕ) (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (f : Fin R → padicComplexPowerSeries p h) :
    vectorJetTruncation k (fun r => onS io β (f r)) =
      ∑ ri : Fin R × multiIndexDegLe h k, io (jetCoefficients h R k f ri) • vectorJetTruncation k (fun r => onS io β (rowMonomial ri r)) := by
  classical
  have h1 : ∀ r, mvSeriesVanishesToOrder k (f r - jetPolynomial (0 : Fin h → ℂ_[p]) (jetCoefficients h R k f) r) := by
    rw [jetCoefficients_jet]; exact (mvSeriesVanishesToOrder_sub_jetPolynomial k 0 f).2
  have e1 : vectorJetTruncation k (fun r => onS io β (f r)) =
      vectorJetTruncation k (fun r => onS io β (jetPolynomial (0 : Fin h → ℂ_[p]) (jetCoefficients h R k f) r)) :=
    vectorJetTruncation_eq_of_seriesVanishesToOrder fun r => by rw [onS_sub]; exact onS_Z io β (h1 r)
  have e2 : (fun r => onS io β (jetPolynomial (0 : Fin h → ℂ_[p]) (jetCoefficients h R k f) r)) =
      ∑ ri : Fin R × multiIndexDegLe h k, io (jetCoefficients h R k f ri) • (fun r => onS io β (rowMonomial ri r)) := by
    have e3 : ∀ r, jetPolynomial (0 : Fin h → ℂ_[p]) (jetCoefficients h R k f) r =
        ∑ ri : Fin R × multiIndexDegLe h k, C (jetCoefficients h R k f ri) * rowMonomial ri r := by
      intro r
      simp only [jetPolynomial, rowMonomial, Fintype.sum_prod_type, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq]
    funext r
    rw [e3, Finset.sum_apply]
    simp only [← restrictionToSigmaHom_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [restrictionToSigmaHom_apply, onS_C, Pi.smul_apply, PowerSeries.smul_eq_C_mul, restrictionToSigmaHom_apply]
  rw [e1, e2, map_sum]
  simp only [map_smul]

theorem trS_lim {h R : ℕ} (k : ℕ) (io : ℂ_[p] →+* CC) (hio : ∀ a, ‖io a‖ = ‖a‖)
    (β : (Fin h → ℤ_[p]) → CC) {α : Type} {F : Filter α} (f : α → Fin R → padicComplexPowerSeries p h)
    (hf : Tendsto (fun a => jetCoefficients h R k (f a)) F (𝓝 0)) :
    Tendsto (fun a => vectorJetTruncation k (fun r => onS io β (f a r))) F (𝓝 0) := by
  have hc : Continuous io := (AddMonoidHomClass.isometry_of_norm io hio).continuous
  have h1 : Tendsto (fun a => ∑ ri : Fin R × multiIndexDegLe h k, io (jetCoefficients h R k (f a) ri) •
      vectorJetTruncation k (fun r => onS io β (rowMonomial ri r))) F
      (𝓝 (∑ ri : Fin R × multiIndexDegLe h k, io ((0 : Fin R × multiIndexDegLe h k → ℂ_[p]) ri) •
        vectorJetTruncation k (fun r => onS io β (rowMonomial ri r)))) :=
    tendsto_finsetSum _ fun ri _ =>
      ((hc.tendsto _).comp (((continuous_apply ri).tendsto _).comp hf)).smul_const _
  simp only [Pi.zero_apply, map_zero, zero_smul, Finset.sum_const_zero] at h1
  exact h1.congr' (Eventually.of_forall fun a => (truncation_onS_eq_sum_jetCoefficients k io β (f a)).symm)

theorem jetCoefficients_lim {h R k : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {α : Type} {F : Filter α}
    (f : α → Fin R → padicComplexPowerSeries p h) (hT : ∀ᶠ a in F, ∀ i, f a i ∈ tateAlgebraEqualRadius ℂ_[p] h r)
    (hf : Tendsto (fun a => vectorGaussNorm r (f a)) F (𝓝 0)) :
    Tendsto (fun a => jetCoefficients h R k (f a)) F (𝓝 0) := by
  have h1 : Tendsto (fun a => vectorGaussNorm r (f a) / r ^ k) F (𝓝 0) := by
    simpa using hf.div_const (r ^ k)
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hT] with a ha
  exact jetCoefficients_le hr0 hr1 _ ha

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.Js
