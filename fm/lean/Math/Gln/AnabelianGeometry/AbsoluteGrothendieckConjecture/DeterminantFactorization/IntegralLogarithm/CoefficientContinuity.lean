import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.CommutesWithSubstitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.JointContinuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntegralLogarithm.ChainRule
namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.ConfigurationProductFibres MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem coeff_flog_eq_sum {h : ℕ} (F : MvPowerSeries (Fin h) ℚ_[p]) (hF : constantCoeff F = 1)
    (I : Fin h →₀ ℕ) : coeff I (formalLogarithm p F) = ∑ n ∈ Finset.range (Finsupp.degree I + 1),
      (if n = 0 then (0 : ℚ_[p]) else (-1) ^ (n + 1) / n) * coeff I ((F - 1) ^ n) := by
  have h0 : constantCoeff (F - 1) = 0 := by simp [hF]
  have hs : PowerSeries.HasSubst (F - 1) := PowerSeries.HasSubst.of_constantCoeff_zero h0
  unfold formalLogarithm
  rw [PowerSeries.coeff_subst hs,
    finsum_eq_sum_of_support_subset (s := Finset.range (Finsupp.degree I + 1)) _ (fun n hn => by
      by_contra hn'
      simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hn'
      exact hn (by simp [IntegralLogarithm₂.lm_coeff_pow_eq_zero h0 (by omega : Finsupp.degree I < n)]))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [PowerSeries.coeff_mk, smul_eq_mul]

section Cont
variable {T : Type} [TopologicalSpace T] (S : Set T)

def padicCoeffContinuousOn {h : ℕ} (f : T → MvPowerSeries (Fin h) ℚ_[p]) : Prop :=
  ∀ I, ContinuousOn (fun t => coeff I (f t)) S

variable {S}

theorem ratCoeffContinuousOn_mul {h : ℕ} {f g : T → MvPowerSeries (Fin h) ℚ_[p]} (hf : padicCoeffContinuousOn S f) (hg : padicCoeffContinuousOn S g) :
    padicCoeffContinuousOn S (fun t => f t * g t) := fun I => by
  simp only [coeff_mul]
  exact continuousOn_finsetSum _ fun x _ => (hf x.1).mul (hg x.2)

theorem ratCoeffContinuousOn_sub_one {h : ℕ} {f : T → MvPowerSeries (Fin h) ℚ_[p]} (hf : padicCoeffContinuousOn S f) :
    padicCoeffContinuousOn S (fun t => f t - 1) := fun I => by
  simp only [map_sub]
  exact (hf I).sub continuousOn_const

theorem ratCoeffContinuousOn_pow {h : ℕ} {f : T → MvPowerSeries (Fin h) ℚ_[p]} (hf : padicCoeffContinuousOn S f) (k : ℕ) :
    padicCoeffContinuousOn S (fun t => f t ^ k) := by
  induction k with
  | zero => exact fun I => by simpa using continuousOn_const
  | succ k ih => simpa [pow_succ] using ratCoeffContinuousOn_mul ih hf

theorem ratCoeffContinuousOn_flog {h : ℕ} {f : T → MvPowerSeries (Fin h) ℚ_[p]} (hf : padicCoeffContinuousOn S f)
    (h1 : ∀ t ∈ S, constantCoeff (f t) = 1) : padicCoeffContinuousOn S (fun t => formalLogarithm p (f t)) := fun I => by
  refine ContinuousOn.congr (f := fun t => ∑ n ∈ Finset.range (Finsupp.degree I + 1),
      (if n = 0 then (0 : ℚ_[p]) else (-1) ^ (n + 1) / n) * coeff I ((f t - 1) ^ n)) ?_
    fun t ht => coeff_flog_eq_sum _ (h1 t ht) I
  exact continuousOn_finsetSum _ fun n _ => continuousOn_const.mul (ratCoeffContinuousOn_pow (ratCoeffContinuousOn_sub_one hf) n I)

theorem ratCoeffContinuousOn_map_of_intCoeffContinuousOn {h : ℕ} {c : T → padicIntMvPowerSeries p h} (hc : integralCoeffContinuousOn S c) :
    padicCoeffContinuousOn S (fun t => (c t).map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])) := fun I => by
  simp only [coeff_map]
  exact continuous_subtype_val.comp_continuousOn (hc I)

theorem intCoeffContinuousOn_of_ratCoeffContinuousOn_map {h : ℕ} {c : T → padicIntMvPowerSeries p h}
    (hc : padicCoeffContinuousOn S (fun t => (c t).map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]))) : integralCoeffContinuousOn S c := by
  intro I t0 ht0
  have h1 := hc I t0 ht0
  simp only [coeff_map] at h1
  show Tendsto _ (𝓝[S] t0) _
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have := Metric.tendsto_nhds.1 h1 ε hε
  filter_upwards [this] with t ht
  exact ht

end Cont

end
end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
